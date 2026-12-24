{-# LANGUAGE OverloadedStrings #-}

-- | Instance search and the solving of instance goals (see notes/TypeClasses.md).
module Language.Sparcl.Typing.Instance (
  SearchResult (..),
  searchInstGoal,
  Unsolved (..),
  solveInstGoals,
  reportLeftoverInstGoals,
  makeInstGoal,
  normTy,
  maxSearchDepth,
  splitClassArgs,
  instancesOverlap,
  -- for the unit tests
  V (..),
  Sub,
  unifyPure,
) where

import Control.Monad (foldM, forM, unless, zipWithM_)
import Control.Monad.IO.Class (liftIO)
import Control.Monad.Reader (asks)
import Data.IORef (newIORef, readIORef, writeIORef)
import Data.List (nub)
import qualified Data.Map as M
import Data.Maybe (fromMaybe, isJust)

import Language.Sparcl.Name
import Language.Sparcl.Pass
import Language.Sparcl.SrcLoc
import Language.Sparcl.Surface.Syntax (Arg (..), Exp (..), LExp)
import Language.Sparcl.Typing.TCMonad
import Language.Sparcl.Typing.Type

maxSearchDepth :: Int
maxSearchDepth = 32

data SearchResult
  = -- | the dictionary and the postponed subgoals
    SFound !(LExp 'TypeCheck) ![InstGoal]
  | -- | undecided because of metas
    SStuck
  | SNoInstance !Ty
  | SAmbiguous !Ty ![Name]
  | STooDeep !Ty

-- | Zonks a type, expands synonyms and drops their records.
normTy :: Ty -> TC Ty
normTy ty = dropSyn <$> (resolveSyn =<< zonkType ty)
  where
    dropSyn (TySyn _ t) = dropSyn t
    dropSyn (TyApp t1 t2) = TyApp (dropSyn t1) (dropSyn t2)
    dropSyn (TyFun m t1 t2) = TyFun (dropSyn m) (dropSyn t1) (dropSyn t2)
    dropSyn (TyInstFun c t) = TyInstFun (dropSyn c) (dropSyn t)
    dropSyn (TyForAll vs (TyQual cs t)) = TyForAll vs (TyQual cs (dropSyn t))
    dropSyn t = t

-- * Unification and matching without side effects

data V = VB TyVar | VM MetaTyVar
  deriving (Eq)

type Sub = [(V, Ty)]

-- | Unification over the given variables (and metas if @metasFlexible@) that writes no metas.
unifyPure :: TypeTable -> [TyVar] -> Bool -> Ty -> Ty -> Maybe Sub
unifyPure tbl vs metasFlexible = go []
  where
    varOf (TyVar v) | v `elem` vs = Just (VB v)
    varOf (TyMetaV m) | metasFlexible = Just (VM m)
    varOf _ = Nothing

    walk s t = case varOf t of
      Just v | Just t' <- lookup v s -> walk s t'
      _ -> t

    go s t1 t2 =
      let t1' = walk s t1
          t2' = walk s t2
      in  case (varOf t1', varOf t2') of
            (Just v1, Just v2) | v1 == v2 -> Just s
            (Just v, _) -> bind s v t2'
            (_, Just v) -> bind s v t1'
            _ -> case (t1', t2') of
              (TyConst c, TyConst d) | c == d -> Just s
              (TyApp a1 a2, TyApp b1 b2) -> goPairs s [(a1, b1), (a2, b2)]
              (TyFun m a1 a2, TyFun n b1 b2) -> goPairs s [(m, n), (a1, b1), (a2, b2)]
              (TyInstFun a1 a2, TyInstFun b1 b2) -> goPairs s [(a1, b1), (a2, b2)]
              (TyVar a, TyVar b) | a == b -> Just s
              (TyMetaV a, TyMetaV b) | a == b -> Just s
              (TyMult m, TyMult n) | m == n -> Just s
              _ -> Nothing

    goPairs = foldM (\s' (a, b) -> go s' a b)

    bind s v t
      | occurs s v t = Nothing
      | kindOfV v /= kindOf tbl t = Nothing
      | otherwise = Just ((v, t) : s)

    kindOfV (VB x) = tyVarKind x
    kindOfV (VM m) = metaKind m

    occurs s v t =
      let t' = walk s t
      in  case varOf t' of
            Just v' -> v == v'
            Nothing -> case t' of
              TyApp t1 t2 -> any (occurs s v) [t1, t2]
              TyFun m t1 t2 -> any (occurs s v) [m, t1, t2]
              TyInstFun c t2 -> any (occurs s v) [c, t2]
              _ -> False

applySub :: Sub -> Ty -> Ty
applySub s = substTy [(v, resolve t) | (VB v, t) <- s]
  where
    resolve t@(TyVar v) = maybe t resolve (lookup (VB v) s)
    resolve (TyApp t1 t2) = TyApp (resolve t1) (resolve t2)
    resolve (TyFun m t1 t2) = TyFun (resolve m) (resolve t1) (resolve t2)
    resolve (TyInstFun c t) = TyInstFun (resolve c) (resolve t)
    resolve t = t

hasMetas :: Ty -> Bool
hasMetas = not . null . metaTyVars

-- * Output parameters

-- | The input and the output arguments of a class application.
splitClassArgs :: ClassTable -> Name -> [Ty] -> ([Ty], [Ty])
splitClassArgs cenv c ts =
  let os = maybe [] ciOutParams (M.lookup c cenv)
      its = zip [0 :: Int ..] ts
  in  ([t | (i, t) <- its, i `notElem` os], [t | (i, t) <- its, i `elem` os])

-- | A class application without its output arguments, as search matches it.
inputPart :: ClassTable -> Ty -> Ty
inputPart cenv (TyCon c ts) = TyCon c (fst (splitClassArgs cenv c ts))
inputPart _ t = t

outputArgs :: ClassTable -> Ty -> [Ty]
outputArgs cenv (TyCon c ts) = snd (splitClassArgs cenv c ts)
outputArgs _ _ = []

-- | Whether the heads of two instance types (of a class with output
--   parameters) match a common goal.
instancesOverlap :: Ty -> Ty -> TC Bool
instancesOverlap ty1 ty2 = do
  tbl <- asks tcTyEnv
  cenv <- asks tcClassEnv
  (vs1, _, hd1) <- splitInstTy <$> normTy ty1
  (vs2, _, hd2) <- splitInstTy <$> normTy ty2
  sks <- mapM newSkolemTyVar vs2
  let hd2' = substTy (zip vs2 (map TyVar sks)) hd2
  pure $ isJust $ unifyPure tbl (vs1 ++ sks) False (inputPart cenv hd1) (inputPart cenv hd2')

-- * Candidates

-- | The local instances and their superclasses, in order of preference.
localCandidates :: Int -> [(Name, Ty)] -> TC ([(Ty, LExp 'TypeCheck)], Bool)
localCandidates budget locals = do
  direct <- forM locals $ \(d, c) -> do
    c' <- normTy c
    pure (c', noLoc (Var (d, c)))
  loop (dedupe [] direct) (dedupe [] direct) budget
  where
    loop acc frontier steps
      | null frontier = pure (acc, False)
      | otherwise = do
          next <- concat <$> mapM supersOf frontier
          let new = dedupe acc next
          if
            | null new -> pure (acc, False)
            | steps <= 0 -> pure (acc, True)
            | otherwise -> loop (acc ++ new) new (steps - 1)

    dedupe seen = foldl (\ys x -> if fst x `elem` map fst (seen ++ ys) then ys else ys ++ [x]) []

    supersOf (TyCon c ts, e) = do
      cenv <- asks tcClassEnv
      case M.lookup c cenv of
        Nothing -> pure []
        Just ci ->
          forM (zip [0 ..] (ciSupers ci)) $ \(i, s) -> do
            s' <- normTy (substTy (zip (ciParams ci) ts) s)
            pure (s', projApp c ci i e)
    supersOf _ = pure []

    projApp c ci i e =
      let l = location e
      in  Loc l (App (Loc l (Var (superProjName c i, superProjType c ci i))) (ExplicitArg e))

-- | Splits an instance type @forall as. {{H1}} -> ... -> {{Hk}} -> C us@.
splitInstTy :: Ty -> ([TyVar], [Ty], Ty)
splitInstTy (TyForAll vs (TyQual _ t)) =
  let (vs', hs, hd) = splitInstTy t in (vs ++ vs', hs, hd)
splitInstTy (TyInstFun h t) =
  let (vs, hs, hd) = splitInstTy t in (vs, h : hs, hd)
splitInstTy t = ([], [], t)

-- * Search

searchInstGoal :: InstGoal -> TC SearchResult
searchInstGoal g = normTy (instGoalTy g) >>= searchTy g 0

searchTy :: InstGoal -> Int -> Ty -> TC SearchResult
searchTy _ depth ty
  | depth > maxSearchDepth = pure (STooDeep ty)
searchTy g depth ty@(TyCon c _) = do
  (locals, cut) <- localCandidates (maxSearchDepth - depth) (instGoalLocals g)
  tbl <- asks tcTyEnv
  cenv <- asks tcClassEnv
  let key = inputPart cenv ty
      matching = [(lt, e) | (lt, e) <- locals, isJust (unifyPure tbl [] False (inputPart cenv lt) key)]
      unifiable = [() | (lt, _) <- locals, isJust (unifyPure tbl [] True (inputPart cenv lt) key)]
  case matching of
    (lt, e) : _ -> do
      determineOutputs cenv lt
      pure (SFound e [])
    []
      | not (null unifiable) -> pure SStuck
      | otherwise -> globals cenv key cut
  where
    determineOutputs cenv found = atInstGoal g $ zipWithM_ unify (outputArgs cenv ty) (outputArgs cenv found)

    globals cenv key cut = do
      ienv <- asks tcInstEnv
      tbl <- asks tcTyEnv
      cands <- forM (maybe [] M.toList (M.lookup c ienv)) $ \(x, ity) -> do
        ity' <- normTy ity
        pure (x, ity, splitInstTy ity')
      let us = [cand | cand@(_, _, (vs, _, hd)) <- cands, isJust (unifyPure tbl vs True (inputPart cenv hd) key)]
      case us of
        [] -> pure (if cut then STooDeep ty else SNoInstance ty)
        [(x, ity, (vs, hs, hd))] -> case unifyPure tbl vs False (inputPart cenv hd) key of
          Nothing -> pure SStuck
          Just s -> do
            r <- commit x ity (map (applySub s) hs)
            case r of
              SFound {} -> determineOutputs cenv (applySub s hd)
              _ -> pure ()
            pure r
        _
          | hasMetas key -> pure SStuck
          | otherwise -> pure (SAmbiguous ty [x | (x, _, _) <- us])

    commit x ity hs = do
      rs <- forM hs $ \h -> do
        h' <- normTy h
        r <- searchTy g (depth + 1) h'
        case r of
          SStuck -> do
            sub <- makeInstGoalLike g h'
            pure (Right (instGoalHole sub, [sub]))
          SFound e gs -> pure (Right (e, gs))
          err -> pure (Left err)
      case [err | Left err <- rs] of
        err : _ -> pure err
        [] -> do
          let l = fromMaybe NoLoc (instGoalLoc g)
              args = [e | Right (e, _) <- rs]
              dict = foldl (\f a -> Loc l (App f (InstArg a))) (Loc l (Var (x, ity))) args
          pure (SFound dict (concat [gs | Right (_, gs) <- rs]))
searchTy _ _ _ = pure SStuck

-- * Goals

-- | Makes a goal without adding it to the list of goals.
makeInstGoal :: [(Name, Ty)] -> Ty -> TC InstGoal
makeInstGoal locals c = do
  g <- newGenName
  ref <- liftIO $ newIORef Nothing
  lv <- askCurrentTcLevel
  l <- asks tcLoc
  ctx <- currentTypeErrorContext
  pure
    InstGoal
      { instGoalId = g
      , instGoalRef = ref
      , instGoalTy = c
      , instGoalLocals = locals
      , instGoalLevel = lv
      , instGoalLoc = l
      , instGoalCtx = ctx
      }

-- | A goal for a subgoal, in the scope of the given goal.
makeInstGoalLike :: InstGoal -> Ty -> TC InstGoal
makeInstGoalLike g c = do
  n <- newGenName
  ref <- liftIO $ newIORef Nothing
  pure g{instGoalId = n, instGoalRef = ref, instGoalTy = c}

instGoalHole :: InstGoal -> LExp 'TypeCheck
instGoalHole g = Loc (fromMaybe NoLoc (instGoalLoc g)) (InstHole () (instGoalId g, instGoalTy g) (instGoalRef g))

-- | What to do with goals that cannot be decided.
data Unsolved
  = -- | put back into the outer list of goals
    PostponeOutward
  | -- | report as errors (the flag: the definition has a signature)
    ReportAtTopLevel Bool

-- | Solves the goals, and retries the ones left while solving binds their metas
--   (an output parameter found by search can determine another goal).
solveInstGoals :: Unsolved -> [InstGoal] -> TC ()
solveInstGoals policy = loop
  where
    loop gs = do
      stuck <- concat <$> mapM solveOne gs
      changed <- or <$> mapM (\(g, ty) -> (/= ty) <$> normTy (instGoalTy g)) stuck
      if changed
        then loop (map fst stuck)
        else mapM_ (unsolved . fst) stuck

    withTy g = do
      ty <- normTy (instGoalTy g)
      pure (g, ty)

    solveOne g = do
      r <- searchInstGoal g
      case r of
        SFound e gs -> do
          liftIO $ writeIORef (instGoalRef g) (Just e)
          mapM withTy gs
        SStuck -> (: []) <$> withTy g
        SNoInstance ty -> do
          gen <- wouldBeGeneralized ty
          atInstGoal g $
            reportError $
              case policy of
                ReportAtTopLevel False | gen -> CannotInferInstArg ty
                _ -> NoInstance ty
          pure []
        SAmbiguous ty ns -> atInstGoal g (reportError (AmbiguousInstances ty ns)) >> pure []
        STooDeep ty -> atInstGoal g (reportError (InstSearchTooDeep ty)) >> pure []

    unsolved g = case policy of
      PostponeOutward -> addInstGoals [g]
      ReportAtTopLevel hasSig -> do
        ty <- normTy (instGoalTy g)
        generalizable <- wouldBeGeneralized ty
        atInstGoal g $
          reportError $
            if not hasSig && generalizable
              then CannotInferInstArg ty
              else AmbiguousInstGoal ty

    wouldBeGeneralized ty = do
      lv <- askCurrentTcLevel
      lvs <- mapM readTcLevelMv (nub (metaTyVars ty))
      pure (any (> lv) lvs)

reportLeftoverInstGoals :: TC ()
reportLeftoverInstGoals = do
  ref <- asks tcInstGoals
  gs <- liftIO $ readIORef ref
  liftIO $ writeIORef ref []
  unless (null gs) $
    mapM_ (\g -> normTy (instGoalTy g) >>= atInstGoal g . reportError . AmbiguousInstGoal) gs
