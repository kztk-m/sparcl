{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE ViewPatterns #-}

module Language.Sparcl.Desugar (
  desugarExp,
  desugarTopDecls,
  runDesugar,
) where

import Data.IORef (IORef, readIORef)
import qualified Data.Map as M
import Data.Void

import Control.Monad
import Control.Monad.Reader
import Control.Monad.State

import Language.Sparcl.Exception (cannotHappen)
import Language.Sparcl.SrcLoc
import Language.Sparcl.Surface.PatSeparation
import qualified Language.Sparcl.Surface.Syntax as S

import Language.Sparcl.Name

import qualified Language.Sparcl.Core.Syntax as C
import Language.Sparcl.Pass
import Language.Sparcl.Typing.TCMonad
import qualified Language.Sparcl.Typing.Type as T

import Language.Sparcl.Pretty hiding (list, (<$>))

-- import Debug.Trace

import Language.Sparcl.DebugPrint

type NameSource = Int -- de Brujin levels

-- Desugaring may refer to types, so it will use type checking monad.
type Desugar a = ReaderT NameSource TC a

-- type MonadDesugar m = (MonadReader Int m, MonadTypeCheck m)

withNewName :: (Name -> Desugar r) -> Desugar r
withNewName k = do
  i <- ask
  local (+ 1) (k (Generated i Desugaring))

withNewNames :: Int -> ([Name] -> Desugar r) -> Desugar r
withNewNames n k = do
  i <- ask
  local (+ n) (k $ map (flip Generated Desugaring) [i .. i + n - 1])

runDesugar :: Desugar a -> TC a
runDesugar m = runReaderT m 0

numberOfArgs :: T.Ty -> Int
numberOfArgs (T.TyForAll _ (T.TyQual _ t)) = numberOfArgs t
numberOfArgs (T.TyFun _ _ t) = numberOfArgs t + 1
-- TODO: no constructor takes instance arguments yet; counted for when
-- constructors may take them.
numberOfArgs (T.TyInstFun _ t) = numberOfArgs t + 1
numberOfArgs _ = 0

desugarExp :: S.LExp 'TypeCheck -> Desugar (C.Exp Name)
desugarExp (Loc _ expr) = go expr
  where
    go :: S.Exp 'TypeCheck -> Desugar (C.Exp Name)

    go (S.Var (x, _)) = return $ C.Var x
    go (S.Lit l) = return $ C.Lit l
    go (S.App e1 a2) =
      mkApp <$> desugarExp e1 <*> desugarExp (S.argExp a2)
    go (S.InstHole () _ ref) = desugarHole ref
    go (S.Abs ps e) | Just xs <- checkAllVars ps = do
      e' <- desugarExp e
      pure $ foldr C.Abs e' xs
      where
        checkAllVars :: [S.LPat 'TypeCheck] -> Maybe [Name]
        checkAllVars [] = pure []
        checkAllVars (x : xs) = liftA2 (:) (checkVar x) (checkAllVars xs)
        checkVar (unLoc -> S.PVar (n, _)) = pure n
        checkVar (unLoc -> S.PInst p) = checkVar p
        checkVar _ = Nothing
    go (S.Abs ps e) = desugarRHS [(ps, S.Clause e (S.HDecls () []) Nothing)]
    go (S.Con (c, ty)) = do
      ty' <- lift $ zonkType ty
      let n = numberOfArgs ty'
      withNewNames n $ \xs -> do
        let b = C.Con c [C.Var x | x <- xs]
        return $ foldr C.Abs b xs
    -- go (S.Con (c,_ty) es) =
    --   C.Con c <$> mapM desugarExp es

    go (S.WTup es) = do
      es' <- mapM desugarExp es
      pure $ C.WTup es'
    go (S.WProj i n) = do
      withNewName $ \x ->
        pure $ C.Abs x (C.WProj i n (C.Var x))
    go (S.Case e alts) = do
      e' <- desugarExp e
      rs' <- desugarAlts alts
      return (C.Case e' rs')
    go S.Lift =
      withNewNames 2 $ \[x, y] ->
        return $ foldr C.Abs (C.Lift (C.Var x) (C.Var y)) [x, y]
    go (S.Sig e _) = desugarExp e
    go (S.Let (S.Decls v _) _) = absurd v
    go (S.Let (S.HDecls xinfo bss) e) =
      case bss of
        [] -> desugarExp e
        bs : rest -> do
          e' <- go (S.Let (S.HDecls xinfo rest) e)
          bs' <-
            mapM
              ( \(Loc _ (S.DDef (n, ty) pcs)) -> do
                  r <- desugarRHS pcs
                  return (n, ty, r)
              )
              bs
          return $ C.Let bs' e'
    go (S.Let1 p1 e1 e2) = go (S.App (noLoc (S.Abs [p1] e2)) (S.ExplicitArg e1))
    go (S.Parens e) = desugarExp e
    go (S.Op v _ _ _) = absurd v
    go (S.Do v _ _ _) = absurd v
    go S.Unlift =
      withNewName $ \x ->
        return $ C.Abs x (C.Unlift (C.Var x))
    go S.RPin =
      withNewName $ \x -> withNewName $ \y ->
        return $ C.Abs x $ C.Abs y $ C.RPin (C.Var x) (C.Var y)
    go (S.RCon (c, ty)) = do
      ty' <- lift $ zonkType ty
      let n = numberOfArgs ty'
      withNewNames n $ \xs -> do
        let b = C.RCon c [C.Var x | x <- xs]
        return $ foldr C.Abs b xs
    go (S.RDO as er) = go (unLoc $ desugarRDO as er)

desugarHole :: IORef (Maybe (S.LExp 'TypeCheck)) -> Desugar (C.Exp Name)
desugarHole ref = do
  sol <- liftIO $ readIORef ref
  case sol of
    Just e -> desugarExp e
    Nothing -> cannotHappen $ text "desugarHole: an unfilled instance hole"

desugarRDO ::[(S.LPat 'TypeCheck, Loc (S.Exp 'TypeCheck))] -> Loc (S.Exp 'TypeCheck) -> Loc (S.Exp 'TypeCheck)
desugarRDO = go [] id
  where
    app e1 e2 = noLoc (S.App e1 (S.ExplicitArg e2))
    go _ _ [] er = er -- this branch is used only for the expressions of the form "revdo in e0"
    go ps kpin [(p, e)] er =
      let pinExp = kpin e
          pat = noLoc $ S.PREV $ foldr1 (\p1 p2 -> makeTuplePatS [p1, p2]) $ reverse (p : ps)
      in  noLoc $ S.Case pinExp [(pat, S.Clause er (S.HDecls () []) Nothing)]
    go ps kpin ((p, e) : as) er =
      let k hole =
            kpin $
              noLoc S.RPin
                `app` e
                `app` noLoc (S.Abs [p] hole)
      in  go (p : ps) k as er

makeTupleExpC :: [C.Exp Name] -> C.Exp Name
makeTupleExpC [e] = e
makeTupleExpC es = C.Con (nameTuple (length es)) es

makeRTupleExpC :: [C.Exp Name] -> C.Exp Name
makeRTupleExpC [e] = e
makeRTupleExpC es = C.RCon (nameTuple (length es)) es

makeTuplePatC :: [C.Pat Name] -> C.Pat Name
makeTuplePatC [p] = p
makeTuplePatC ps = C.PCon (nameTuple (length ps)) ps

makeCase :: (Ord n) => C.Exp n -> [(C.Pat n, C.Exp n)] -> C.Exp n
makeCase (C.Con n []) [(C.PCon m [], e)] | n == m = e
makeCase e0 [(C.PVar x, e)] = mkApp (mkAbs x e) e0
makeCase e0 alts = C.Case e0 alts

-- Removes apparent eta-redex.
mkAbs :: (Ord n) => n -> C.Exp n -> C.Exp n
mkAbs n (C.App e (C.Var m)) | n == m && n `notElem` C.freeVars e = e
mkAbs n e = C.Abs n e

mkApp :: (Eq n) => C.Exp n -> C.Exp n -> C.Exp n
mkApp (C.Abs n e) e1 =
  case punchHoleAffine n e of
    Just c -> c e1
    Nothing -> C.App (C.Abs n e) e1
-- subst n e1 e
mkApp e1 e2 = C.App e1 e2

-- data CheckSubst a = Substituted a
--                   | Untouched   a
--                   deriving Functor

data Occ a = Once !a | None !a | More
  deriving Functor

liftO2 :: (a -> b -> r) -> Occ a -> Occ b -> Occ r
liftO2 f (None a) (None b) = None (f a b)
liftO2 f (None a) (Once b) = Once (f a b)
liftO2 f (Once a) (None b) = Once (f a b)
liftO2 _ (Once _) (Once _) = More
liftO2 _ _ _ = More

-- @punchHoleAffine n e@ checks if @n@ occurs at most once in @e@, and
-- returned a holed expression if so.

punchHoleAffine :: forall n. (Eq n) => n -> C.Exp n -> Maybe (C.Exp n -> C.Exp n)
punchHoleAffine n = conv . go
  where
    conv More = Nothing
    conv (None f) = Just f
    conv (Once f) = Just f

    list :: (Monad f) => [Occ (f a)] -> Occ (f [a])
    list = foldr (liftO2 $ liftM2 (:)) (None $ pure [])

    go :: C.Exp n -> Occ (C.Exp n -> C.Exp n)
    go (C.Var x)
      | x == n = Once id
      | otherwise = None (const $ C.Var x)
    go (C.Lit l) = None (const $ C.Lit l)
    go (C.App e1 e2) =
      liftO2 (liftM2 C.App) (go e1) (go e2)
    go (C.Abs x e)
      | x == n = None (const $ C.Abs x e)
      | otherwise = fmap (C.Abs x) <$> go e
    go (C.Con c es) =
      fmap (C.Con c) <$> list (map go es)
    go (C.WProj i nn e) =
      fmap (C.WProj i nn) <$> go e
    go (C.WTup es) = fmap C.WTup <$> list (map go es)
    go (C.Case _ _) = More
    go (C.Let _ _) = More
    go (C.RCase _ _) = More
    go (C.Lift e1 e2) =
      liftO2 (liftM2 C.Lift) (go e1) (go e2)
    go (C.Unlift e) = fmap C.Unlift <$> go e
    go (C.RCon c es) =
      fmap (C.RCon c) <$> list (map go es)
    go (C.RPin e1 e2) =
      liftO2 (liftM2 C.RPin) (go e1) (go e2)

desugarRHS :: [([S.LPat 'TypeCheck], S.Clause 'TypeCheck)] -> Desugar (C.Exp Name)
desugarRHS pcs = withNewNames len $ \ns -> do
  let e0 = makeTupleExpC [C.Var n | n <- ns]
  let alts = map (\(ps, c) -> (makeTuplePatS ps, c)) pcs
  alts' <- desugarAlts alts
  return $ foldr C.Abs (makeCase e0 alts') ns
  where
    len = case pcs of
      [] -> 0
      (ps, _) : _ -> length ps

-- |
-- 'fillCPat' does the opposite of 'separatePat', but it generates
-- 'C.Pat' instead of 'S.Pat'.
fillCPat :: CPat -> [C.Pat Name] -> C.Pat Name
fillCPat = evalState . go
  where
    next :: State [C.Pat Name] (C.Pat Name)
    next = do
      ~(p : ps) <- get -- lazy pattern to avoid requiring MonadFail Identity.
      put ps
      return p

    go :: CPat -> State [C.Pat Name] (C.Pat Name)
    go (CPVar x) = return (C.PVar x)
    go (CPCon c ps) = C.PCon c <$> mapM go ps
    --    go (CPBang p)   = C.PBang <$> go p
    go CPHole = next

convertClauseU :: S.Clause 'TypeCheck -> Desugar (C.Exp Name)
convertClauseU (S.Clause body ws Nothing) =
  desugarExp (noLoc $ S.Let ws body)
convertClauseU _ = error "Cannot happen."

convertClauseR :: S.Clause 'TypeCheck -> Desugar (C.Exp Name, C.Exp Name)
convertClauseR (S.Clause body ws wi) = do
  body' <- desugarExp (noLoc $ S.Let ws body)
  we' <- case wi of
    Just e -> desugarExp e
    Nothing -> constTrue
  return (body', we')

constTrue :: Desugar (C.Exp Name)
constTrue = withNewName $ \n -> return $ C.Abs n $ C.Con conTrue []

-- generateWithExp _ = withNewName $ \n -> withNewName $ \n' ->
--   -- FIXME: more sophisticated with-exp generation.
--   return $ C.Bang $ C.Abs n $ C.Case (C.Var n) [ (C.PBang (C.PVar n'), C.Con conTrue []) ]

desugarAlts :: [(S.LPat 'TypeCheck, S.Clause 'TypeCheck)] -> Desugar [(C.Pat Name, C.Exp Name)]
desugarAlts alts = do
  -- grouping alts that have the same unidir patterns.
  let altss = groupAlts alts
  debugPrint 3 $ text "Common patterns:" <+> ppr [cp | (cp, _, _) <- concat altss]
  mapM makeGroup altss
  where
    makeGroup [(cp, subs, c)]
      | any isRevStarPart subs = makeRevStarCase cp subs c
    makeGroup ralts
      | any (\(_, subs, _) -> any isRevStarPart subs) ralts =
          cannotHappen $ text "desugarAlts: a rev* clause that is not alone in its group"
      | otherwise = makeBCases [(cp, map revPat subs, c) | (cp, subs, c) <- ralts]

    isRevStarPart (RevStarPart _ _) = True
    isRevStarPart (RevPart _) = False

    revPat (RevPart p) = p
    revPat (RevStarPart _ p) = p

    makeBCases :: [(CPat, [S.LPat 'TypeCheck], S.Clause 'TypeCheck)] -> Desugar (C.Pat Name, C.Exp Name)
    makeBCases [] = error "Cannot happen"
    makeBCases ((cp, [], c) : _) = do
      -- In this case, the original pattern does not have any REV.
      -- so @length ralts > 1@ means that thare are some redundant patterns.
      -- TOOD: say warning.

      let p = fillCPat cp []
      e <- convertClauseU c
      return (p, e)
    makeBCases ralts@((cp, firstSub, _) : _) =
      -- Notice that all @cp@ and @length sub@ are the same in @ralts@.
      withNewNames len $ \xs -> do
        let outP = fillCPat cp [C.PVar x | x <- xs]
        let re0 = makeRTupleExpC [C.Var x | x <- xs]

        pes <- forM ralts $ \(_, sub, c) -> do
          sub' <- mapM desugarPat sub
          let rp = makeTuplePatC sub'
          (re, rw) <- convertClauseR c
          return (rp, re, rw)
        return (outP, C.RCase re0 pes)
      where
        len = length firstSub

-- | A clause with rev* patterns.
makeRevStarCase :: CPat -> [RevPart] -> S.Clause 'TypeCheck -> Desugar (C.Pat Name, C.Exp Name)
makeRevStarCase cp subs c = withNewNames (length subs) $ \xs -> do
  let parts = zip xs subs
      revs = [(x, p) | (x, RevPart p) <- parts]
      stars = [(x, h, p) | (x, RevStarPart h p) <- parts]
  body <- foldr revStarBind (convertClauseU c) stars
  e <-
    if null revs
      then pure body
      else do
        rp <- makeTuplePatC <$> mapM (desugarPat . snd) revs
        w <- constTrue
        pure $ C.RCase (makeRTupleExpC [C.Var x | (x, _) <- revs]) [(rp, body, w)]
  return (fillCPat cp [C.PVar x | x <- xs], e)

-- | Binds the variables of a rev* pattern for a body.
revStarBind :: (Name, S.XPREVStar 'TypeCheck, S.LPat 'TypeCheck) -> Desugar (C.Exp Name) -> Desugar (C.Exp Name)
revStarBind (x, (_, ref), p) k = do
  p' <- desugarPat p
  case p' of
    C.PVar y -> mkApp . C.Abs y <$> k <*> pure (C.Var x)
    _ -> do
      d <- desugarHole ref
      let unpairE = mkApp (C.Var nameUnpairE) d
          ununitE = mkApp (C.Var nameUnunitE) d
      let ys = C.freeVarsP p'
          proj e = C.RCase (C.Var x) . (\w -> [(p', e, w)]) <$> constTrue
      case ys of
        [] -> do
          e <- proj (makeRTupleExpC [])
          mkApp (mkApp ununitE e) <$> k
        [y] -> mkApp . C.Abs y <$> k <*> proj (C.Var y)
        _ -> do
          e <- proj (foldr1 (\a b -> makeRTupleExpC [a, b]) (map C.Var ys))
          unpairs unpairE e ys
  where
    unpairs unpairE e [y1, y2] = mkApp (mkApp unpairE e) . C.Abs y1 . C.Abs y2 <$> k
    unpairs unpairE e (y : ys) = withNewName $ \r ->
      mkApp (mkApp unpairE e) . C.Abs y . C.Abs r <$> unpairs unpairE (C.Var r) ys
    unpairs _ _ _ = cannotHappen $ text "revStarBind: fewer than two variables"

desugarPat :: S.LPat 'TypeCheck -> Desugar (C.Pat Name)
desugarPat = go . unLoc
  where
    go (S.PVar (x, _ty)) = return $ C.PVar x
    go (S.PCon (c, _ty) ps) = C.PCon c <$> mapM desugarPat ps
    go _ = error "desugarPat: Cannot happen."

desugarTopDecls ::
  ClassTable -- classes declared in this module
  -> ClassTable -- all classes in scope
  -> [TypedDefault]
  -> [TypedInstance]
  -> [TypedEffectInstance]
  -> S.Decls 'TypeCheck (S.LDecl 'TypeCheck)
  -> Desugar (C.Bind Name)
desugarTopDecls _ _ _ _ _ (S.Decls v _) = absurd v
desugarTopDecls ownClasses allClasses defaults insts effectInsts (S.HDecls _ bss) = do
  let defs = [(n, ty, pcs) | bs <- bss, Loc _ (S.DDef (n, ty) pcs) <- bs]
  defBinds <- forM defs $ \(n, ty, pcs) -> do
    e <- desugarRHS pcs
    return (n, ty, e)
  classBinds <- concat <$> mapM (uncurry desugarClass) (M.toList ownClasses)
  defaultBinds <- forM defaults $ \td -> do
    e <- desugarRHS (tdClauses td)
    return (defaultName (tdMethod td), tdType td, e)
  instBinds <- mapM (desugarInstance allClasses) insts
  effectBinds <- mapM (desugarEffectInstance allClasses) effectInsts
  return $ defBinds ++ classBinds ++ defaultBinds ++ instBinds ++ effectBinds

-- | The methods and superclass projections of class @c@.
desugarClass :: Name -> ClassInfo -> Desugar (C.Bind Name)
desugarClass c ci = do
  let m = length (ciSupers ci)
      n = m + length (ciMethods ci)
  methods <- forM (zip [m ..] (ciMethods ci)) $ \(j, (meth, sigTy)) -> do
    e <- dictField c n j
    return (meth, methodType c (ciParams ci) sigTy, e)
  supers <- forM [0 .. m - 1] $ \i -> do
    e <- dictField c n i
    return (superProjName c i, superProjType c ci i, e)
  return $ methods ++ supers

-- | @\d -> case d of <dict C> x_0 ... x_(n-1) -> x_i@
dictField :: Name -> Int -> Int -> Desugar (C.Exp Name)
dictField c n i = withNewNames (n + 1) $ \case
  d : xs -> return $ C.Abs d (C.Case (C.Var d) [(C.PCon (dictName c) (map C.PVar xs), C.Var (xs !! i))])
  [] -> cannotHappen $ text "dictField: no names"

-- | The value of an instance generated by an effect declaration.
desugarEffectInstance :: ClassTable -> TypedEffectInstance -> Desugar (Name, T.Ty, C.Exp Name)
desugarEffectInstance cenv te = do
  let c = teClass te
  ci <- maybe (cannotHappen $ text "desugarEffectInstance: unknown class" <+> ppr c) return (M.lookup c cenv)
  unless (length (teSupers te) == length (ciSupers ci)) $
    cannotHappen $
      text "desugarEffectInstance: superclass dictionaries of" <+> ppr (teName te)
  let ds = map fst (teLocals te)
  arrow <- desugarExp (teArrow te)
  let sups = [foldl C.App (C.Var s) (map C.Var ds) | s <- teSupers te]
      impls = [C.App (C.Var (effectHookName m)) arrow | (m, _) <- ciMethods ci]
  return (teName te, teType te, foldr C.Abs (C.Con (dictName c) (sups ++ impls)) ds)

-- | The value of an instance declaration.
desugarInstance :: ClassTable -> TypedInstance -> Desugar (Name, T.Ty, C.Exp Name)
desugarInstance cenv ti = do
  let c = tiClass ti
  ci <- maybe (cannotHappen $ text "desugarInstance: unknown class" <+> ppr c) return (M.lookup c cenv)
  let ds = map fst (tiLocals ti)
  unless (length (tiSupers ti) == length (ciSupers ci)) $
    cannotHappen $
      text "desugarInstance: superclass dictionaries of" <+> ppr (tiName ti)
  e <- withNewName $ \self -> do
    sups <- mapM desugarExp (tiSupers ti)
    impls <- forM (ciMethods ci) $ \(meth, _) ->
      case [pcs | (meth', _, pcs) <- tiMethods ti, meth' == meth] of
        pcs : _ -> do
          body <- desugarRHS pcs
          return $ foldl C.App body (map C.Var ds)
        []
          | meth `elem` tiDefaulted ti -> return $ C.App (C.Var (defaultName meth)) (C.Var self)
          | otherwise -> cannotHappen $ text "desugarInstance: no implementation of" <+> ppr meth
    let dict = C.Con (dictName c) (sups ++ impls)
    return $ C.Let [(self, headTy (tiType ti), dict)] (C.Var self)
  return (tiName ti, tiType ti, foldr C.Abs e ds)
  where
    headTy (T.TyForAll _ (T.TyQual _ t)) = headTy t
    headTy (T.TyInstFun _ t) = headTy t
    headTy t = t
