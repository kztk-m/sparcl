{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ViewPatterns #-}

module Language.Sparcl.Typing.Typing (
  inferExp,
  inferTopDecls,
  -- for the unit tests
  instantiateQ,
  quantify,
) where

import Control.Monad
import Control.Monad.Except
import Control.Monad.IO.Class (liftIO)
import Control.Monad.Reader (asks, local)
import Data.IORef (newIORef, readIORef)
import Data.Maybe (catMaybes, fromMaybe)
import Data.Void

-- import Control.Monad.Writer

import qualified Data.Map as M

import Control.Arrow (first)

import Language.Sparcl.Literal
import Language.Sparcl.Multiplicity
import Language.Sparcl.Name
import Language.Sparcl.Pass
import Language.Sparcl.SrcLoc
import Language.Sparcl.Surface.Syntax hiding (
  TConstraint (..),
  Ty (..),
 )
import Language.Sparcl.Surface.PatSeparation (RevPart (..), groupAlts, makeTuplePatS)
import Language.Sparcl.Typing.Constraint
import Language.Sparcl.Typing.Instance
import Language.Sparcl.Typing.TCMonad
import Language.Sparcl.Typing.Type

import qualified Language.Sparcl.Core.Syntax as C (DDecl (..), TDecl (..))

import Language.Sparcl.DebugPrint
import Language.Sparcl.Exception (cannotHappen)
import qualified Language.Sparcl.Surface.Syntax as S

import Language.Sparcl.Pretty as D hiding ((<$>))

-- import Data.Maybe (isNothing)

import Data.Graph (flattenSCC, stronglyConnComp)
import Data.List (findIndex, foldl', nub, zip4, (\\))

-- import Control.Exception (evaluate)
-- import           Debug.Trace

-- * Written types

-- | Converts a written type-level expression and infers its kind.
ty2ty :: M.Map Name TyVar -> S.LTy 'Renaming -> TC (Ty, Kind)
ty2ty env lty = do
  (t, _, k) <- convTy False env lty
  pure (t, k)

-- | 'ty2ty' with an expected kind.
ty2tyAt :: M.Map Name TyVar -> Kind -> S.LTy 'Renaming -> TC Ty
ty2tyAt env k lty = do
  (t, k') <- ty2ty env lty
  expectKind lty t k' k
  pure t

-- | Converts a written type of kind @Type@ and fixes its kinds.
convertWrittenTy :: S.LTy 'Renaming -> TC Ty
convertWrittenTy lty = ty2tyAt M.empty typeKi lty >>= zonkKinds

-- | 'ty2ty', optionally returning the constraints of nested qualified types.
convTy :: Bool -> M.Map Name TyVar -> S.LTy 'Renaming -> TC (Ty, [TyConstraint], Kind)
convTy fl env lty@(Loc loc ty) = case ty of
  S.TVar x -> case M.lookup x env of
    Just v -> pure (TyVar v, [], tyVarKind v)
    Nothing -> cannotHappen $ text "ty2ty: unbound type variable" <+> ppr x
  S.TCon c -> do
    checkSynArity loc c 0
    k <- kindOfTyName loc c
    pure (TyConst c, [], k)
  S.TApp _ _ -> do
    case unLoc (fst (splitSurfaceApp lty)) of
      S.TCon c -> checkSynArity loc c (length (snd (splitSurfaceApp lty)))
      _ -> pure ()
    convApp fl env lty
  S.TParens t -> convTy fl env t
  S.TArr m t1 t2 -> do
    (m', csm) <- convAt fl env multKi m
    (t1', cs1) <- convAt fl env typeKi t1
    (t2', cs2) <- convAt fl env typeKi t2
    pure (TyFun m' t1' t2', csm ++ cs1 ++ cs2, typeKi)
  S.TInstArr c t -> do
    (c', csc) <- convAt fl env typeKi c
    (t', cst) <- convAt fl env typeKi t
    pure (TyInstFun c' t', csc ++ cst, typeKi)
  S.TForall _ _ -> do
    t' <- convForall env [] lty
    pure (t', [], typeKi)
  S.TKind t kd -> do
    (t', cs, k) <- convTy fl env t
    let k' = kindFromSurface kd
    expectKind t t' k k'
    pure (t', cs, k')
  S.TQual cs t -> do
    cs' <- concat <$> mapM (convConstraint env) cs
    (t', cs2) <- convAt True env typeKi t
    if fl
      then pure (t', cs' ++ cs2, typeKi)
      else pure (TyForAll [] (TyQual (cs' ++ cs2) t'), [], typeKi)
  S.TMult m -> pure (TyMult m, [], multKi)

-- | 'convTy' with an expected kind.
convAt :: Bool -> M.Map Name TyVar -> Kind -> S.LTy 'Renaming -> TC (Ty, [TyConstraint])
convAt fl env k lty = do
  (t, cs, k') <- convTy fl env lty
  expectKind lty t k' k
  pure (t, cs)

convApp :: Bool -> M.Map Name TyVar -> S.LTy 'Renaming -> TC (Ty, [TyConstraint], Kind)
convApp fl env lty@(Loc loc ty) = case ty of
  S.TApp t1 t2 -> do
    (t1', cs1, k1) <- convApp fl env t1
    (t2', cs2, k2) <- convTy fl env t2
    k1' <- zonkType k1
    (ka, kr) <- case k1' of
      TyCon a [ka, kr] | a == nameKiArr -> pure (ka, kr)
      TyMetaV _ -> do
        ka <- newMetaKind
        kr <- newMetaKind
        _ <- unifyKind k1' (arrKi ka kr)
        pure (ka, kr)
      _ -> atLoc loc $ do
        reportError $ NotAFunctionKind t1' k1'
        abortTyping
    expectKind t2 t2' k2 ka
    pure (TyApp t1' t2', cs1 ++ cs2, kr)
  S.TParens t -> convApp fl env t
  S.TCon c -> do
    k <- kindOfTyName loc c
    pure (TyConst c, [], k)
  _ -> convTy fl env lty

convForall :: M.Map Name TyVar -> [TyVar] -> S.LTy 'Renaming -> TC Ty
convForall env vs lty = case unLoc (S.stripTParens lty) of
  S.TForall b t -> do
    v <- binderTyVar b
    convForall (M.insert (S.tyBinderName b) v env) (v : vs) t
  _ -> do
    (t', cs) <- convAt True env typeKi lty
    pure $ TyForAll (reverse vs) (TyQual cs t')

-- | A type variable for a binder: the annotated kind, or a kind meta.
binderTyVar :: S.TyBinder 'Renaming -> TC TyVar
binderTyVar (S.TyBinder x mk) = BoundTv x <$> maybe newMetaKind (pure . kindFromSurface) mk

convConstraint :: M.Map Name TyVar -> S.TConstraint 'Renaming -> TC [TyConstraint]
convConstraint env (S.MSub ts1 ts2) =
  msub <$> mapM (ty2tyAt env multKi) ts1 <*> mapM (ty2tyAt env multKi) ts2
convConstraint env (S.TyEq t1 t2) = do
  (t1', k1) <- ty2ty env t1
  t2' <- ty2tyAt env k1 t2
  pure [TyEq t1' t2']

expectKind :: S.LTy 'Renaming -> Ty -> Kind -> Kind -> TC ()
expectKind lty t actual expected = do
  ok <- unifyKind actual expected
  unless ok $ atLoc (location lty) $ do
    reportError $ KindMismatch t expected actual
    abortTyping

kindOfTyName :: SrcSpan -> Name -> TC Kind
kindOfTyName loc c = do
  tbl <- asks tcTyEnv
  case kindOfName tbl c of
    Just k -> pure k
    Nothing -> atLoc loc $ do
      reportError $ UnknownTypeName c
      abortTyping

-- | Rejects a partially applied synonym.
checkSynArity :: SrcSpan -> Name -> Int -> TC ()
checkSynArity loc c n = do
  syns <- asks tcSyn
  case M.lookup c syns of
    Just (ns, _) | n < length ns -> atLoc loc $ do
      reportError $ Other $ D.hsep [D.text "Type synonym", D.dquotes (ppr c), D.text "must be fully-applied."]
      abortTyping
    _ -> pure ()

splitSurfaceApp :: S.LTy 'Renaming -> (S.LTy 'Renaming, [S.LTy 'Renaming])
splitSurfaceApp = go []
  where
    go acc (Loc _ (S.TApp t1 t2)) = go (t2 : acc) t1
    go acc (Loc _ (S.TParens t)) = go acc t
    go acc t = (t, acc)

kindFromSurface :: S.LTy 'Renaming -> Kind
kindFromSurface (Loc _ k) = case k of
  S.TCon c -> TyConst c
  S.TApp k1 k2 -> TyApp (kindFromSurface k1) (kindFromSurface k2)
  S.TParens k' -> kindFromSurface k'
  _ -> cannotHappen $ text "kindFromSurface: not a kind"

-- | Zonks the kinds in a type, defaulting undetermined ones to @Type@.
zonkKinds :: Ty -> TC Ty
zonkKinds = go
  where
    go (TyVar v) = TyVar <$> zonkTyVarKind v
    go (TyConst c) = pure (TyConst c)
    go (TyMetaV m) = pure (TyMetaV m)
    go (TyApp t1 t2) = TyApp <$> go t1 <*> go t2
    go (TyFun m t1 t2) = TyFun <$> go m <*> go t1 <*> go t2
    go (TyInstFun c t) = TyInstFun <$> go c <*> go t
    go (TyForAll vs (TyQual cs t)) =
      TyForAll <$> mapM zonkTyVarKind vs <*> (TyQual <$> mapM goC cs <*> go t)
    go (TySyn o u) = TySyn <$> go o <*> go u
    go (TyMult m) = pure (TyMult m)
    goC (MSub t ts) = MSub <$> go t <*> mapM go ts
    goC (TyEq t1 t2) = TyEq <$> go t1 <*> go t2

zonkTyVarKind :: TyVar -> TC TyVar
zonkTyVarKind (BoundTv n k) = BoundTv n <$> zonkDefaultKind k
zonkTyVarKind v = pure v

zonkDefaultKind :: Kind -> TC Kind
zonkDefaultKind k = do
  k' <- zonkType k
  forM_ (metaTyVars k') $ \m -> writeTyVar m typeKi
  zonkType k'

msub :: [Ty] -> [Ty] -> [TyConstraint]
msub ts1 ts2 = [MSub t1 ts2 | t1 <- ts1]

msubMult :: Multiplication -> Multiplication -> [TyConstraint]
msubMult m1 m2 = msub (m2ty m1) (m2ty m2)

tryUnify :: Ty -> Ty -> TC ()
tryUnify t1 t2 = whenChecking (CheckingEquality t1 t2) $ unify t1 t2

-- See subsCheckSigma in S. Peyton Jones+: Practical type inference for arbitrary-rank types, JFP 2007
subsumptionCheckPoly :: Bool -> PolyTy -> PolyTy -> TC ()
subsumptionCheckPoly isRightGiven ty1 polyTy2 = do
  debugPrint 2 $ text "subsumptionCheckPoly: checking" <+> ppr ty1 <+> "is at least as polymorphic as" <+> ppr polyTy2

  -- save the current constraints, as checking discharges constraints in ty1
  (skolTyVars, TyQual given ty2) <- skolemize polyTy2

  (_, cs) <- gatherConstraint $ subsumptionCheckBody isRightGiven ty1 ty2

  debugPrint 2 $ text "subsumptionCheckPoly: " <> ppr given <+> "==>" <+> ppr cs

  currentTcLevel <- askCurrentTcLevel
  invisibleMetaVars <-
    filterM
      ( \m -> do
          lv <- readTcLevelMv m
          return $ lv > currentTcLevel
      )
      (nub $ metaTyVars cs ++ metaTyVars ty1)

  -- Constrain given => cs holds.
  if null given
    then do csOrig <- readConstraint; setConstraint (cs ++ csOrig)
    else addImpConstraint invisibleMetaVars given cs

  -- q <- solveInferredConstraint True [] given cs

  -- unless (null q) $ do
  --   debugPrint 2 $ text "implication failure at subsumptionCheckPoly"
  --   reportError $ ImplicationCheckFail given q

  ftyVars <- freeTyVars <$> mapM zonkType [ty1, polyTy2]

  let escaped = filter (`elem` ftyVars) skolTyVars

  unless (null escaped) $
    reportError $
      LessPolymorphic ty1 polyTy2 escaped

-- See subsCheckRho in S. Peyton Jones+: Practical type inference for arbitrary-rank types, JFP 2007
subsumptionCheckBody :: Bool -> PolyTy -> BodyTy -> TC ()
subsumptionCheckBody isRightGiven ty1_ ty2_ = do
  ty1 <- zonkType ty1_
  ty2 <- zonkType ty2_
  case (ty1, ty2) of
    (TyForAll _ _, _) -> do
      bodyTy1 <- instantiate ty1 -- discharge constraint
      subsumptionCheckBody isRightGiven bodyTy1 ty2
    (TyInstFun c1 r1, TyInstFun c2 r2) -> do
      if isRightGiven then tryUnify c1 c2 else tryUnify c2 c1
      subsumptionCheckBody isRightGiven r1 r2
    (TyFun m1 a1 r1, _) -> do
      (a2, m2, r2) <- ensureFunTy ty2
      subsumptionCheckFun isRightGiven a1 m1 r1 a2 m2 r2
    (_, TyFun m2 a2 r2) -> do
      (a1, m1, r1) <- ensureFunTy ty1
      subsumptionCheckFun isRightGiven a1 m1 r1 a2 m2 r2
    _ ->
      if isRightGiven then tryUnify ty1 ty2 else tryUnify ty2 ty1

subsumptionCheckFun :: Bool -> MonoTy -> MultTy -> MonoTy -> MonoTy -> MultTy -> MonoTy -> TC ()
subsumptionCheckFun isRightGiven a1 m1 r1 a2 m2 r2 = do
  -- To use a1 # m1 -> r1 as a2 # m2 -> r1, the following condition must hold
  --  * a2 can be used as a1
  --  * r1 can be used as r2
  --  * m2 is more than m1 (it is safe to use a linear function as an unrestricted one)
  addConstraint [MSub m1 [m2]] -- FIXME: shortcut the case where either one is constant
  subsumptionCheckPoly (not isRightGiven) a2 a1
  subsumptionCheckBody isRightGiven r1 r2

instantiatePatPoly :: PolyTy -> Expected PolyTy -> TC ()
instantiatePatPoly t (Infer ref) = writeTCRef ref t
instantiatePatPoly t (Check t') = subsumptionCheckPoly True t t'

instantiatePoly :: PolyTy -> Expected BodyTy -> TC ()
instantiatePoly t (Infer ref) = do
  t' <- instantiate t -- discharge constraints
  writeTCRef ref t'
instantiatePoly t (Check t') = do
  debugPrint 3 $ text "Checking:" <+> ppr t <+> "is an instance of" <+> ppr t'
  subsumptionCheckBody True t t' -- discharge constraints of t

instantiate :: PolyTy -> TC MonoTy
instantiate t = do
  TyQual cs' t' <- instantiateQ t
  addConstraint cs'
  return t'

instantiateQ :: PolyTy -> TC QualTy
instantiateQ (TyForAll ts qt) = do
  ms <- mapM (newMetaTyWithKind . tyVarKind) ts
  let subs = zip ts ms
  -- debugPrint 3 $ "Inst:" <+> align ((ppr $ TyForAll ts qt) <+> text "--->" <> line <> ppr (substTyQ subs qt) )
  return $ substTyQ subs qt
instantiateQ t = return $ TyQual [] t

expectRevTy :: Expected BodyTy -> TC BodyTy
expectRevTy expectedTy = do
  dummy <- newMetaTy
  instantiatePoly (revTy dummy) expectedTy
  pure dummy

ensureRevTy :: BodyTy -> TC BodyTy
ensureRevTy ty = do
  argTy <- newMetaTy
  tryUnify (revTy argTy) ty
  return argTy

-- | Forces a type to the form @m r@.
ensureInEffect :: Ty -> BodyTy -> TC ()
ensureInEffect m ty = do
  argTy <- newMetaTy
  tryUnify (TyApp m argTy) ty

-- | The goal @EffectR ?m@ shared by the rev* patterns of a binding, if any.
withRevStarGoal :: [LPat 'Renaming] -> (Maybe Ty -> TC a) -> TC a
withRevStarGoal ps k
  | any hasPRevStar ps = do
      cenv <- asks tcClassEnv
      unless (M.member nameClassEffectR cenv) $
        atLocMaybe (locPS ps) $
          reportError RevStarNoEffectR >> abortTyping
      m <- TyMetaV <$> newMetaTyVar (arrKi typeKi typeKi)
      hole <- atLocMaybe (locPS ps) $ newInstGoal (TyCon nameClassEffectR [m])
      h <- case unLoc hole of
        InstHole () g ref -> pure (g, ref)
        _ -> cannotHappen $ text "withRevStarGoal: not a hole"
      local (\tc -> tc{tcRevStarHole = Just h}) $ k (Just m)
  | otherwise = local (\tc -> tc{tcRevStarHole = Nothing}) $ k Nothing

-- | A clause with rev* must be the only one in its group.
checkRevStarGroups :: [(LPat 'TypeCheck, Maybe SrcSpan)] -> TC ()
checkRevStarGroups pls =
  forM_ (groupAlts pls) $ \g ->
    when (length g > 1) $
      case [l | (_, subs, l) <- g, any isRevStarPart subs] of
        l : _ -> atLocMaybe l $ reportError RevStarNotAlone
        [] -> pure ()
  where
    isRevStarPart (RevStarPart _ _) = True
    isRevStarPart (RevPart _) = False

ensureFunTy :: BodyTy -> TC (PolyTy, MultTy, BodyTy)
ensureFunTy (TyFun m argTy resTy) = pure (argTy, m, resTy)
ensureFunTy ty = do
  argTy <- newMetaTy
  m <- newMetaMult
  resTy <- newMetaTy
  tryUnify (TyFun m argTy resTy) ty
  return (argTy, m, resTy)

-- | Zonks a type and expands the synonyms at its top.
shapeOf :: Ty -> TC Ty
shapeOf ty = stripSyn <$> (resolveSyn =<< zonkType ty)

-- | An argument position: explicit, written instance pattern, or inserted instance pattern.
data Slot
  = Explicit PolyTy MultTy
  | Inst Ty
  | Inserted Name Ty

isInstPat :: LPat p -> Bool
isInstPat (Loc _ (PInst _)) = True
isInstPat _ = False

-- | Aligns the argument patterns with the arrows of a type.
alignPatsTy :: [LPat 'Renaming] -> BodyTy -> TC ([Slot], BodyTy)
alignPatsTy [] ty = pure ([], ty)
alignPatsTy ps@(p : rest) ty = do
  shape <- shapeOf ty
  case shape of
    TyInstFun c t
      | isInstPat p -> first (Inst c :) <$> alignPatsTy rest t
      | otherwise -> do
          d <- newGenName
          first (Inserted d c :) <$> alignPatsTy ps t
    TyMetaV _ | isInstPat p -> atLoc (location p) $ do
      reportError InstPatNeedsAnnotation
      abortTyping
    _ | isInstPat p -> atLoc (location p) $ do
      reportError NotInstArgPosition
      abortTyping
    _ -> do
      ty' <- zonkType ty
      (argTy, m, resTy) <- ensureFunTy ty'
      first (Explicit argTy m :) <$> alignPatsTy rest resTy

-- | The patterns of a clause with the inserted instance patterns added.
expandSlots :: [Slot] -> [LPat 'Renaming] -> TC ([LPat 'Renaming], [Multiplication], [PolyTy], [(Name, Ty)])
expandSlots [] [] = pure ([], [], [], [])
expandSlots (Explicit t m : ss) (p : ps) = do
  q <- ty2mult m
  (ps', qs, ts, ls) <- expandSlots ss ps
  pure (p : ps', q : qs, t : ts, ls)
expandSlots (Inst c : ss) (p : ps) = do
  (ps', qs, ts, ls) <- expandSlots ss ps
  pure (p : ps', omega : qs, c : ts, (instPatVar p, c) : ls)
  where
    instPatVar (Loc _ (PInst (Loc _ (PVar x)))) = x
    instPatVar (Loc _ (PInst (Loc _ (PWild x)))) = x
    instPatVar _ = cannotHappen $ text "expandSlots: an instance pattern must bind a variable"
expandSlots (Inserted d c : ss) ps = do
  (ps', qs, ts, ls) <- expandSlots ss ps
  pure (noLoc (PInst (noLoc (PVar d))) : ps', omega : qs, c : ts, (d, c) : ls)
expandSlots _ _ = cannotHappen $ text "expandSlots: patterns and slots do not match"

litTy :: Literal -> TC MonoTy
litTy (LitInt _) = return $ TyCon nameTyInt []
litTy (LitChar _) = return $ TyCon nameTyChar []
litTy (LitDouble _) = return $ TyCon nameTyDouble []
litTy (LitRational _) = return $ TyCon nameTyRational []

hasPRev :: LPat 'Renaming -> Bool
hasPRev (Loc _ p) = go p
  where
    go :: Pat 'Renaming -> Bool
    go (PCon _ ps) = any hasPRev ps
    go (PREV _) = True
    go _ = False

hasPRevStar :: LPat 'Renaming -> Bool
hasPRevStar (Loc _ p) = go p
  where
    go :: Pat 'Renaming -> Bool
    go (PCon _ ps) = any hasPRevStar ps
    go (PREVStar _ _) = True
    go _ = False

checkPatsTyK ::
  [LPat 'Renaming]
  -> [Multiplication]
  -> [Expected PolyTy]
  -> TC a
  -> TC (a, [LPat 'TypeCheck], [(Name, PolyTy, Multiplication)])
checkPatsTyK ps ms ts comp = do
  (req, cs, ps', bind) <- checkPatsTy ps ms ts
  readConstraint >>= \r -> debugPrint 4 $ red $ "CC:" <+> ppr r
  res <-
    withVars [(n, t) | (n, t, _) <- bind] $
      if req
        then do
          -- GADT constructor is used so we need to increase IC-level to check the body.
          (a, ics) <- gatherConstraint $ pushIcLevel comp
          addImpConstraint [] cs ics
          return a
        else do
          comp
  readConstraint >>= \r -> debugPrint 4 $ red $ "CC:" <+> ppr r
  return (res, ps', bind)

checkPatsTy ::
  [LPat 'Renaming]
  -> [Multiplication]
  -> [Expected PolyTy]
  -> TC (Bool, [TyConstraint], [LPat 'TypeCheck], [(Name, PolyTy, Multiplication)])
checkPatsTy [] [] [] = return (False, [], [], [])
checkPatsTy (p : ps) (m : ms) (t : ts) = do
  (req_ps, cs_ps, ps', bind) <- checkPatsTy ps ms ts
  (req_p, cs_p, p', pbind) <- checkPatTy p m t
  return (req_p || req_ps, cs_p ++ cs_ps, p' : ps', pbind ++ bind)
checkPatsTy _ _ _ = error "Cannot happen."

checkPatTy ::
  LPat 'Renaming
  -> Multiplication
  -> Expected PolyTy
  -> TC (Bool, [TyConstraint], LPat 'TypeCheck, [(Name, PolyTy, Multiplication)])
checkPatTy = checkPatTyWork False

checkGADTConstructorInRev :: SrcSpan -> Name -> TC ()
checkGADTConstructorInRev loc c = do
  ConTy _ ys constr args _ <- askConType loc c
  unless (null ys && null constr && all (isMultiplicityOne . snd) args) $
    -- FIXME: is it too conservative? Can we allow constructors that comes with existential quantifications?
    reportError $
      Other $
        hsep ["A GADT-style constructor", hcat [text "'", ppr c, text "'"], "is not allowed in the reversible context."]
  where
    isMultiplicityOne (TyMult One) = True
    isMultiplicityOne _ = False

checkPatTyWork ::
  Bool
  -> LPat 'Renaming
  -> Multiplication
  -> Expected PolyTy
  -> TC (Bool, [TyConstraint], LPat 'TypeCheck, [(Name, PolyTy, Multiplication)])
checkPatTyWork isUnderRev (Loc loc pat) pmult expected = do
  (req, cs, pat', bind) <- atLoc loc $ go pat
  return (req, cs, Loc loc pat', bind)
  where
    go (PVar x)
      | Infer ref <- expected = do
          ty <- newMetaTy
          writeTCRef ref ty
          pure (False, [], PVar (x, ty), [(x, ty, pmult)])
      | Check pTy <- expected =
          return (False, [], PVar (x, pTy), [(x, pTy, pmult)])
    go (PCon c ps) = do
      ConTy xs ys q_ args_ ret_ <- askConType loc c

      -- Reject GADT-style constructors in rev.
      when isUnderRev $ checkGADTConstructorInRev loc c

      uvars <- mapM (newMetaTyVar . tyVarKind) xs
      evars <- mapM newSkolemTyVar ys

      let tbl = zip xs (map TyMetaV uvars) ++ zip ys (map TyVar evars)
      let q = map (substTyC tbl) q_
          args = map (\(t, m) -> (substTy tbl t, substTy tbl m)) args_
          ret = substTy tbl ret_

      unless (length ps == length args) $ do
        reportError $
          Other $
            hsep
              [ "Constructor"
              , ppr c
              , "takes"
              , ppr (length args)
              , "arguments"
              , "but here passed is"
              , ppr (length ps)
              ]
        abortTyping

      instantiatePatPoly ret expected

      (req, cs, ps', bind) <-
        foldr (\(reqj, csj, pj', bindj) (req, cs, ps', bind) -> (reqj || req, csj ++ cs, pj' : ps', bindj ++ bind)) (False, [], [], [])
          <$> zipWithM
            ( \pj (tj, mj) -> do
                m <- ty2mult mj
                checkPatTyWork isUnderRev pj (lub m pmult) (Check tj)
            )
            ps
            args

      let tyOfC = foldr (\(t, m) r -> TyFun m t r) ret args
      return (not (null q) || not (null ys) || req, q ++ cs, PCon (c, tyOfC) ps', bind)
    go (PREV p) = do
      when isUnderRev $
        atLoc (location p) $
          reportError $
            Other $
              text "rev patterns cannot be nested."

      ty <- newMetaTy
      instantiatePatPoly (revTy ty) expected
      (req, cs, p', bind) <- checkPatTyWork True p pmult (Check ty)
      let bind' = map (\(x, t, m) -> (x, revTy t, m)) bind

      forM_ bind' $ \(x, _, m) ->
        -- TODO: Add good error messages.
        --- addConstraint $ msubMult m one
        whenChecking (CheckingMultiplicities x MCLinearity (m2ty m) [one]) $ constrainLessThan m one

      return (req, cs, PREV p', bind')
    go (PREVStar () p) = do
      when isUnderRev $ do
        reportError $ Other $ text "rev* patterns cannot be nested in rev or rev* patterns."
        abortTyping

      h <-
        asks tcRevStarHole >>= \case
          Just h -> pure h
          Nothing -> do
            reportError $ Other $ text "rev* patterns cannot be used here."
            abortTyping

      ty <- newMetaTy
      instantiatePatPoly (revTy ty) expected
      (req, cs, p', bind) <- checkPatTyWork True p pmult (Check ty)
      let bind' = map (\(x, t, m) -> (x, revTy t, m)) bind

      forM_ bind' $ \(x, _, m) ->
        whenChecking (CheckingMultiplicities x MCLinearity (m2ty m) [one]) $ constrainLessThan m one

      return (req, cs, PREVStar h p', bind')
    go (PWild x) = do
      -- this is only possible when pmult is omega
      -- tryUnify pmult (TyMult Omega)
      (req, cs, Loc _ (PVar x'), _bind) <- checkPatTyWork isUnderRev (noLoc $ PVar x) omega expected
      -- cs must be []
      addConstraint $ msubMult omega pmult
      return (req, cs, PWild x', [])
    go (PInst (Loc l p))
      | Check c <- expected =
          let x = case p of
                PVar y -> y
                PWild y -> y
                _ -> cannotHappen $ text "checkPatTyWork: an instance pattern must bind a variable"
          in  pure (False, [], PInst (Loc l (PVar (x, c))), [(x, c, pmult)])
      | otherwise = cannotHappen $ text "checkPatTyWork: an instance pattern in Infer mode"

constrainLessThan :: Multiplication -> Multiplication -> TC ()
constrainLessThan m1 (m2ty -> []) =
  forM_ (m2ty m1) $ \q -> unify q (TyMult One)
constrainLessThan (m2ty -> [TyMult Omega]) m2 =
  forM_ (m2ty m2) $ \q -> unify (TyMult Omega) q
constrainLessThan m1 m2 = addConstraint (msubMult m1 m2)

locPS :: [LPat p] -> Maybe SrcSpan
locPS [] = Nothing
locPS ps = Just $ mconcat $ map location ps

atLocMaybe :: Maybe SrcSpan -> TC a -> TC a
atLocMaybe Nothing = id
atLocMaybe (Just x) = atLoc x

constrainVars :: [(Name, Multiplication)] -> UseMap -> TC ()
constrainVars [] _ = return ()
constrainVars ((x, q) : xqs) m = do
  -- let dx = hsep [ text "linearity of", dquotes (ppr x) <> text ", but it is used more than once" ]
  case lookupUseMap x m of
    Just mul -> do
      constrainVars xqs m
      -- addConstraint $ msubMult mul q
      whenChecking (CheckingMultiplicities x MCUnknown (m2ty mul) (m2ty q)) $ constrainLessThan mul q
    Nothing -> do
      -- whenChecking (OtherContext dx) $ unify q (TyMult Omega)
      constrainVars xqs m
      -- addConstraint $ msubMult omega q
      whenChecking (CheckingMultiplicities x MCUnrestrictedness [omega] (m2ty q)) $ constrainLessThan omega q

-- TODO: sig-expression is buggy.

-- | Infers the type of an expression without inserting trailing instance arguments.
inferTy :: LExp 'Renaming -> TC (LExp 'TypeCheck, BodyTy, UseMap)
inferTy = withExpandLast DontExpandLast . inferTyWork

-- | Infers the type of an expression, inserting trailing instance arguments.
inferTyExpandM :: LExp 'Renaming -> Multiplication -> TC (LExp 'TypeCheck, BodyTy, UseMap)
inferTyExpandM lexp m = do
  (lexp', ty, umap) <- withExpandLast ExpandLast $ inferTyWork lexp
  pure (lexp', ty, raiseUse m umap)

-- | Inference under the current expand-last flag.
inferTyWork :: LExp 'Renaming -> TC (LExp 'TypeCheck, BodyTy, UseMap)
inferTyWork (Loc loc expr) = go expr
  where
    -- go (Sig e tySyn) = do
    --   let sigTy = ty2ty tySyn
    --   (e', polyTy, umap, cs) <- inferPolyTy e
    --   tryCheckMoreGeneral loc polyTy sigTy
    --   (cs', ty') <- instantiate sigTy
    --   -- (e', umap, cs) <- checkTy e ty'
    --   return (e', ty', umap, cs'++cs)
    go e = do
      ref <- newTCRef (error "inferTy: empty result")
      (e', umap) <- checkTy (Loc loc e) (Infer ref)
      ty <- readTCRef ref
      return (e', ty, umap)

flattenSpine :: LExp 'Renaming -> (LExp 'Renaming, [Arg 'Renaming])
flattenSpine = go []
  where
    go as (Loc _ (App f a)) = go (a : as) f
    go as@(_ : _) (Loc _ (Parens e)) = go as e
    go as e = (e, as)

-- | Checks an application, inserting omitted instance arguments.
checkSpine :: LExp 'Renaming -> [Arg 'Renaming] -> Expected BodyTy -> TC (Exp 'TypeCheck, UseMap)
checkSpine hd args expectedTy = do
  (hd', hdTy, hdUmap) <- case hd of
    Loc l (Var x) -> do
      tyOfX <- askType l x
      pure (Loc l (Var (x, tyOfX)), tyOfX, singletonUseMap x)
    _ -> inferTy hd
  (res, resTy, argsUmap) <- goArgs hd hd' hdTy args
  expand <- asks tcExpandLast
  (res', resTy') <- case expand of
    ExpandLast -> insertTrailing res resTy
    DontExpandLast -> pure (res, resTy)
  instantiatePoly resTy' expectedTy
  pure (unLoc res', mergeUseMap hdUmap argsUmap)
  where
    -- f: the partial application so far (for error contexts); f': its typed version
    goArgs ::
      LExp 'Renaming
      -> LExp 'TypeCheck
      -> PolyTy
      -> [Arg 'Renaming]
      -> TC (LExp 'TypeCheck, PolyTy, UseMap)
    goArgs _ f' ty [] = pure (f', ty, M.empty)
    goArgs f f' ty (a : as) = do
      shape <- shapeOf ty
      case (shape, a) of
        (TyForAll _ _, _) -> do
          ty' <- instantiate shape
          goArgs f f' ty' (a : as)
        (TyInstFun c t, InstArg e) -> do
          (e', umapE) <- checkTyM e (Check c) omega
          let l = location f <> location e
          (res, rTy, umapR) <-
            goArgs (Loc l (App f a)) (Loc l (App f' (InstArg e'))) t as
          pure (res, rTy, mergeUseMap umapE umapR)
        (TyInstFun c t, ExplicitArg _) -> do
          hole <- atExp f $ atLoc (location f) $ newInstGoal c
          goArgs f (Loc (location f) (App f' (InstArg hole))) t (a : as)
        (TyMetaV _, InstArg e) -> atExp f $ atLoc (location e) $ do
          reportError InstArgUnknownFun
          abortTyping
        (_, InstArg e) -> atExp f $ atLoc (location e) $ do
          reportError NotInstArgPosition
          abortTyping
        (_, ExplicitArg e) -> do
          ty' <- zonkType ty
          (argTy, m, resTy) <- atExp f $ atLoc (location f) $ ensureFunTy ty'
          mul <- ty2mult m
          (e', umapE) <- checkPolyTyM e argTy mul
          let l = location f <> location e
          (res, rTy, umapR) <-
            goArgs (Loc l (App f a)) (Loc l (App f' (ExplicitArg e'))) resTy as
          pure (res, rTy, mergeUseMap umapE umapR)

    insertTrailing :: LExp 'TypeCheck -> PolyTy -> TC (LExp 'TypeCheck, PolyTy)
    insertTrailing f' ty = do
      shape <- shapeOf ty
      case shape of
        TyForAll _ _ -> do
          ty' <- instantiate shape
          insertTrailing f' ty'
        TyInstFun c t -> do
          hole <- atLoc (location f') $ newInstGoal c
          insertTrailing (Loc (location f') (App f' (InstArg hole))) t
        _ -> pure (f', ty)

-- | Makes a goal for an instance argument and returns its hole.
newInstGoal :: Ty -> TC (LExp 'TypeCheck)
newInstGoal c = do
  g <- newGenName
  ref <- liftIO $ newIORef Nothing
  locals <- asks tcLocalInsts
  lv <- askCurrentTcLevel
  l <- asks tcLoc
  ctx <- currentTypeErrorContext
  addInstGoals
    [ InstGoal
        { instGoalId = g
        , instGoalRef = ref
        , instGoalTy = c
        , instGoalLocals = locals
        , instGoalLevel = lv
        , instGoalLoc = l
        , instGoalCtx = ctx
        }
    ]
  pure $ Loc (fromMaybe NoLoc l) (InstHole () (g, c) ref)

checkTyM :: LExp 'Renaming -> Expected BodyTy -> Multiplication -> TC (LExp 'TypeCheck, UseMap)
checkTyM lexp ty m = do
  (lexp', umap) <- checkTy lexp ty
  return (lexp', raiseUse m umap)

checkTy :: LExp 'Renaming -> Expected BodyTy -> TC (LExp 'TypeCheck, UseMap)
checkTy lexp@(Loc loc expr) expectedTy = do
  -- insertion of an abstraction for an expected instance argument
  inserted <- case expectedTy of
    Check t | not (bindsItself expr) -> do
      shape <- shapeOf t
      pure $ case shape of
        TyInstFun c t' -> Just (c, t')
        _ -> Nothing
    _ -> pure Nothing
  case inserted of
    Just (c, t') -> atLoc loc $ do
      d <- newGenName
      (e', umap) <- withVars [(d, c)] $ withLocalInsts [(d, c)] $ checkTy lexp (Check t')
      pure (Loc loc (Abs [Loc loc (PInst (Loc loc (PVar (d, c))))] e'), M.delete d umap)
    Nothing ->
      fmap (first $ Loc loc) $ atLoc loc $ atExp lexp $ setFlag $ go expr
  where
    bindsItself (Abs (p : _) _) = isInstPat p
    bindsItself (Parens _) = True
    bindsItself (Sig _ _) = True
    bindsItself _ = False

    setFlag = case expectedTy of
      Check _ -> withExpandLast ExpandLast
      Infer _ -> id

    -- first3 f (a,b,c) = (f a, b, c)

    go :: Exp 'Renaming -> TC (Exp 'TypeCheck, UseMap)
    go (WTup es) = do
      let n = length es
      tys <- mapM (const newMetaTy) [1 .. n]
      instantiatePoly (TyCon (nameTyWTuple n) tys) expectedTy
      (es', ms) <- unzip <$> zipWithM checkTy es (map Check tys)
      let m = if null ms then M.empty else foldr1 multiplyUseMap ms
      pure (WTup es', m)
    go (WProj i n) = do
      -- it has type &(a_1,...,a_n) # p -> a_i
      tys <- mapM (const newMetaTy) [1 .. n]
      let ti = tys !! i
      let wTupleTy = TyCon (nameTyWTuple n) tys

      instantiatePoly (TyFun (TyMult One) wTupleTy ti) expectedTy
      pure (WProj i n, emptyUseMap)
    go (Var x) = checkSpine (Loc loc (Var x)) [] expectedTy
    go (Lit l) = do
      ty <- litTy l
      instantiatePoly ty expectedTy
      return (Lit l, M.empty)
    go (Abs pats e) | Check eTy <- expectedTy = do
      (slots, resTy) <- alignPatsTy pats eTy
      (pats1, qs, ts, locals) <- expandSlots slots pats

      ((e', umap), pats', bind) <- withLocalInsts locals $ withRevStarGoal pats $ \mm -> checkPatsTyK pats1 qs (map Check ts) $ do
        when (any hasPRev pats) $ void $ ensureRevTy resTy
        forM_ mm $ \m -> ensureInEffect m resTy
        checkTy e (Check resTy)

      let xqs = map (\(x, _, q) -> (x, q)) bind
      atLocMaybe (locPS pats) $ constrainVars xqs umap

      pure (Abs pats' e', foldr (M.delete . fst) umap xqs)
    go (Abs pats e) | Infer ref <- expectedTy = do
      forM_ (filter isInstPat pats) $ \p -> atLoc (location p) $ do
        reportError InstPatNeedsAnnotation
        abortTyping
      -- multiplicity of arguments
      ts <- mapM (const newMetaTy) pats
      qs <- mapM (const newMetaMult) pats
      qs' <- mapM ty2mult qs

      ((e', retTy, umap), pats', bind) <- withRevStarGoal pats $ \mm -> checkPatsTyK pats qs' (map Check ts) $ do
        res@(_, retTy, _) <- inferTy e
        when (any hasPRev pats) $ void $ ensureRevTy retTy
        forM_ mm $ \m -> ensureInEffect m retTy
        pure res

      let xqs = map (\(x, _, q) -> (x, q)) bind

      atLocMaybe (locPS pats) $ constrainVars xqs umap
      writeTCRef ref (foldr (uncurry tyarr) retTy $ zip qs ts)

      return (Abs pats' e', foldr (M.delete . fst) umap xqs)
    go e@(App _ _) =
      let (hd, args) = flattenSpine (Loc loc e)
      in  checkSpine hd args expectedTy
    go (InstHole v _ _) = absurd v
    go (Do v _ _ _) = absurd v
    go (Let1 p e1 e2) = do
      patMult <- ty2mult =<< newMetaMult
      (e1', ty1, umap1) <- inferTyExpandM e1 patMult

      ((e2', umap2), [p'], bind) <- withRevStarGoal [p] $ \mm -> checkPatsTyK [p] [patMult] [Check ty1] $ do
        when (hasPRev p) $ do
          -- When p contains rev, we ensure that expectedTy must the form of rev _
          dummy <- newMetaTy
          instantiatePoly (revTy dummy) expectedTy
        forM_ mm $ \m -> do
          dummy <- newMetaTy
          instantiatePoly (TyApp m dummy) expectedTy
        checkTy e2 expectedTy

      let xqs = map (\(x, _, q) -> (x, q)) bind

      atLoc (location p) $ constrainVars xqs umap2
      let umap2' = foldr (M.delete . fst) umap2 xqs

      return (Let1 p' e1' e2', mergeUseMap umap1 umap2')
    go (Con c) = do
      tyOfC <- askType loc c
      instantiatePoly tyOfC expectedTy
      return (Con (c, tyOfC), M.empty)
    go (Sig e ty_) = do
      annTy <- convertWrittenTy ty_
      checkClassTypesAt (location ty_) annTy
      (e', umap) <- checkPolyTy e annTy
      instantiatePoly annTy expectedTy
      pure (unLoc e', umap)
    go Lift = do
      tyA <- newMetaTy
      tyB <- newMetaTy
      instantiatePoly (liftTy tyA tyB) expectedTy
      return (Lift, M.empty)
      where
        liftTy tyA tyB =
          (tyA *-> tyB) *-> (tyB *-> tyA) *-> (revTy tyA -@ revTy tyB)
    go Unlift = do
      tyA <- newMetaTy
      tyB <- newMetaTy
      instantiatePoly (unliftTy tyA tyB) expectedTy
      return (Unlift, M.empty)
      where
        unliftTy tyA tyB =
          (revTy tyA -@ revTy tyB) *-> tupleTy [tyA *-> tyB, tyB *-> tyA]
    go RPin = do
      tyA <- newMetaTy
      tyB <- newMetaTy
      instantiatePoly (pinTy tyA tyB) expectedTy
      return (RPin, M.empty)
      where
        pinTy tyA tyB =
          revTy tyA *-@ (tyA *-> revTy tyB) *-@ revTy (tupleTy [tyA, tyB])
    go (Parens e) = do
      (e', umap) <- checkTy e expectedTy
      return (Parens e', umap)
    go (Op () op e1 e2) =
      checkSpine (Loc loc (Var op)) [ExplicitArg e1, ExplicitArg e2] expectedTy
    go (RCon c) = do
      tyOfC_ <- askType loc c

      -- Reject GADT-style constructors
      checkGADTConstructorInRev loc c

      let tyOfC = addRev tyOfC_
      instantiatePoly tyOfC expectedTy
      return (RCon (c, tyOfC), M.empty)
      where
        addRev (TyForAll xs (TyQual cs t)) = TyForAll xs (TyQual cs $ addRev t)
        -- FIXME: m must be one
        addRev (TyFun m t1 t2) = TyFun m (revTy t1) (addRev t2)
        addRev t = revTy t
    go (Let decls e) = do
      (decls', bind, umapLet) <- inferDecls False decls
      (e', umap) <- withVars bind $ checkTy e expectedTy
      return (Let decls' e', mergeUseMap umap umapLet)
    go (Case e0 alts) = do
      p <- newMetaTyVar multKi -- multiplicity of e0
      mul <- ty2mult (TyMetaV p)

      (e0', tyPat, umap0) <- inferTyExpandM e0 mul
      (alts', umapA) <- checkAltsTy alts tyPat mul expectedTy

      return (Case e0' alts', mergeUseMap umap0 umapA)

    -- NB: This constructor will be removed in near future.
    go (RDO as0 er) = do
      (as0', bind, umap) <- goAs as0
      let bind' = map (\(x, t, _) -> (x, revTy t)) bind
      let xs = map (\(x, _) -> x) bind'
      let xqs = [(x, one) | x <- xs]

      (er', umapr) <- withVars bind' $ checkTy er expectedTy
      constrainVars xqs umapr

      return (RDO as0' er', mergeUseMap umap (foldr M.delete umapr xs))
      where
        goAs [] = return ([], [], M.empty)
        goAs ((p, e) : as) = do
          tyE <- newMetaTy
          (e', umapE) <- checkTy e (Check $ revTy tyE)

          -- (p', bind)  <- checkPatTy p omega tyE

          -- let xqs = map (\(x,_,q) -> (x,q)) bind

          -- (as', bindAs, umapAs) <- withVars [ (n,t) | (n,t,_) <- bind ] $ goAs as

          ((as', bindAs, umapAs), [p'], bind) <- withRevStarGoal [] $ \_ -> checkPatsTyK [p] [omega] [Check tyE] $ do
            goAs as
          let xqs = map (\(x, _, q) -> (x, q)) bind

          atLoc (location p) $ constrainVars xqs umapAs

          return
            ( (p', e') : as'
            , bindAs ++ bind
            , mergeUseMap (foldr (M.delete . fst) umapAs xqs) umapE
            )

checkGeneralizeTy :: SrcSpan -> Bool -> MonoTy -> UseMap -> PolyTy -> TC ()
checkGeneralizeTy loc isTopLevel ty um polyTy2
  | not isTopLevel
  , Just monoTy2 <- testMonoTy polyTy2 =
      atLoc loc $ unify ty monoTy2
  | otherwise =
      checkPolymorphicEnough loc ty um polyTy2

checkPolyTyM :: LExp 'Renaming -> PolyTy -> Multiplication -> TC (LExp 'TypeCheck, UseMap)
checkPolyTyM lexp ty m = do
  (lexp', umap) <- checkPolyTy lexp ty
  return (lexp', raiseUse m umap)

checkPolyTy :: LExp 'Renaming -> PolyTy -> TC (LExp 'TypeCheck, UseMap)
checkPolyTy lexp ty = do
  (skolemTyVars, TyQual given bodyTy) <- skolemize ty

  ((res, umap), csExp) <- gatherConstraint $ pushLevel $ checkTy lexp (Check bodyTy)

  currentTcLevel <- askCurrentTcLevel
  invisibleMetaVars <-
    filterM
      ( \m -> do
          lv <- readTcLevelMv m
          return $ lv > currentTcLevel
      )
      (nub $ metaTyVars csExp)

  -- FIXME: is the following really ok?
  if null given
    then do csOrig <- readConstraint; setConstraint (csExp ++ csOrig)
    else addImpConstraint invisibleMetaVars given csExp

  umapVars <- freeTyVars <$> mapM zonkType [t | m <- M.elems umap, t <- m2ty m]
  tyVars <- freeTyVars <$> zonkType ty

  let escaped = filter (`elem` (tyVars ++ umapVars)) skolemTyVars

  unless (null escaped) $
    reportError $
      CannotHavePolyTy ty escaped

  pure (res, umap)

checkPolymorphicEnough :: SrcSpan -> MonoTy -> UseMap -> PolyTy -> TC ()
checkPolymorphicEnough loc ty1_ um polyTy2 = atLoc loc $ do
  debugPrint 4 $ "PolyTy" <+> text (show polyTy2)
  ty1 <- zonkType ty1_
  cs <- mapM zonkTypeIC =<< readConstraint
  setConstraint []

  currentTcLevel <- askCurrentTcLevel
  umapVars <- metaTyVars <$> mapM zonkType [t | m <- M.elems um, t <- m2ty m]

  generalizable <-
    filterM
      ( \m -> do
          lv <- readTcLevelMv m
          return $ lv > currentTcLevel
      )
      ((nub $ metaTyVars ty1 ++ metaTyVars cs) \\ umapVars)

  -- if unification
  let escapedMetaVars = metaTyVars ty1 \\ generalizable

  (skolemTyVars, TyQual given ty2) <- skolemize polyTy2

  readConstraint >>= \r -> debugPrint 4 $ red $ "CC:" <+> ppr r
  unify ty1 ty2
  readConstraint >>= \r -> debugPrint 4 $ red $ "CC:" <+> ppr r

  escapedVars <- freeTyVars <$> mapM zonkMetaTyVar escapedMetaVars

  when (any (`elem` skolemTyVars) escapedVars) $ do
    reportError $ GeneralizeFail ty1 ty2 $ filter (`elem` skolemTyVars) escapedVars

  invisible <- metaTyVars <$> mapM zonkMetaTyVar generalizable

  q <- solveInferredConstraint True invisible given cs

  unless (null q) $ do
    reportError $ ImplicationCheckFail invisible given q

tryGeneralizeTy :: Bool -> MonoTy -> UseMap -> TC PolyTy
tryGeneralizeTy isTopLevel ty_ u = do
  if isTopLevel
    then generalizeTy ty_ u
    else do
      ty <- zonkType ty_
      debugPrint 3 $ "Generalization of" <+> ppr ty <+> "is suppressed."
      return ty

-- NB: @generalizeTy@ makes the current constraint empty
generalizeTy :: MonoTy -> UseMap -> TC PolyTy
generalizeTy ty_ um = do
  cs <- readConstraint
  setConstraint []

  q <- solveInferredConstraint False [] [] cs

  ty <- zonkType ty_

  currentTcLevel <- askCurrentTcLevel
  umapVars <- metaTyVars <$> mapM zonkType [t | m <- M.elems um, t <- m2ty m]

  let qty = TyQual q ty

  generalizable <-
    filterM
      ( \m -> do
          lv <- readTcLevelMv m
          return $ lv > currentTcLevel
      )
      (metaTyVars qty \\ umapVars)

  -- Generalization captures all the constraints
  let qty' = TyQual q ty

  polyTy <- quantify generalizable qty'
  debugPrint 2 $
    text "Gen"
      <> brackets (text $ show currentTcLevel)
      <> text ":"
        <+> align
          ( vsep
              [ text "Generalizable" <+> ppr generalizable
              , group (align (group (ppr qty) <> line <> text "-->" <> line <> group (ppr polyTy)))
              ]
          )

  setConstraint []

  return polyTy

-- where
--   refersTo :: TyConstraint -> [MetaTyVar] -> Bool
--   refersTo (MSub m ms)  vs = any (`elem` vs) $ metaTyVars (m:ms)
--   refersTo (TyEq t1 t2) vs = any (`elem` vs) $ metaTyVars [t1,t2]

inferPolyTy :: Bool -> LExp 'Renaming -> TC (LExp 'TypeCheck, PolyTy, UseMap)
inferPolyTy isMultipleUse expr = do
  ((expr', ty, umap), goals) <- gatherInstGoals $ pushLevel $ inferTy expr

  solveInstGoals (ReportAtTopLevel False) goals

  -- (umapM, csM) <- if isMultipleUse then raiseUse (TyMult Omega) umap
  --                 else return (umap, [])
  let umapM = if isMultipleUse then raiseUse omega umap else umap

  polyTy <- generalizeTy ty umapM

  return (expr', polyTy, umapM)

inferExp :: LExp 'Renaming -> TC (LExp 'TypeCheck, PolyTy)
inferExp expr = do
  -- ty <- newMetaTy
  -- (expr', _, cs) <- checkTy expr ty
  -- cs' <- simplifyConstraints cs
  -- ty' <- zonkTypeQ (TyQual cs' ty)
  -- envMetaVars <- getMetaTyVarsInEnv
  -- let mvs = metaTyVarsQ [ty']
  -- polyTy <- quantify (mvs \\ envMetaVars) ty'
  -- trace (prettyShow ty' ++ " --> " ++ prettyShow polyTy) $ return (expr', polyTy)
  (expr', polyTy, _) <- inferPolyTy True expr
  reportLeftoverInstGoals
  return (expr', polyTy)

checkAltsTy ::
  [(LPat 'Renaming, Clause 'Renaming)]
  -> BodyTy
  -> Multiplication
  -> Expected BodyTy
  -> TC ([(LPat 'TypeCheck, Clause 'TypeCheck)], UseMap)
checkAltsTy alts patTy q bodyTy = do
  -- parallel $ map checkAltTy alts
  res@(alts', _) <- gatherAltUC =<< mapM checkAltTy alts
  checkRevStarGroups [(p, Just (location p)) | (p, _) <- alts']
  pure res
  where
    checkAltTy (pat, c) = do
      -- (pat', bind) <- checkPatTy pat q patTy
      -- (c', umap)   <- withVars [ (n,t) | (n,t,_) <- bind ] $ checkClauseTy c bodyTy

      ((c', umap), [pat'], bind) <- withRevStarGoal [pat] $ \mm -> checkPatsTyK [pat] [q] [Check patTy] $ do
        when (hasPRev pat) $ do
          dummy <- newMetaTy
          instantiatePoly (revTy dummy) bodyTy
        forM_ mm $ \m -> do
          dummy <- newMetaTy
          instantiatePoly (TyApp m dummy) bodyTy
        checkClauseTy c bodyTy

      let xqs = map (\(x, _, qq) -> (x, qq)) bind
      atLoc (location pat) $ constrainVars xqs umap
      return ((pat', c'), foldr (M.delete . fst) umap xqs)

-- checkAltTy (p, c) = do
--   (p', ubind, lbind) <- checkPatTy p patTy
--   c' <- withUVars ubind $ withLVars lbind $ checkClauseTy c bodyTy
--   return (p', c')

gatherAltUC ::
  [(a, UseMap)]
  -> TC ([a], UseMap)
gatherAltUC [] = return ([], M.empty)
gatherAltUC ((obj, umap) : triples) = go obj umap triples
  where
    go s um [] = return ([s], um)
    go s um ((s', um') : ts) = do
      (ss, umR) <- go s' um' ts
      -- (um2, cs2) <- maxUseMap um umR
      let um2 = multiplyUseMap um umR
      return (s : ss, um2)

inferDecls ::
  Bool -- is top level
  -> Decls 'Renaming (LDecl 'Renaming)
  -> TC (Decls 'TypeCheck (LDecl 'TypeCheck), [(Name, PolyTy)], UseMap)
inferDecls _ (Decls v _) = absurd v
inferDecls isTopLevel (HDecls _ dss) = do
  (dss', bind, umap) <- go [] dss
  return (HDecls () dss', bind, umap)
  where
    go bs [] = return ([], bs, M.empty)
    go bs (ds : rest) = do
      (ds', bind, umap) <- inferMutual isTopLevel ds
      (rest', bs', umap') <- withVars bind $ go (bind ++ bs) rest
      return (ds' : rest', bs', mergeUseMap umap umap')

-- | Checks the contents of @{{ }}@ in a type.
checkClassTypes :: Ty -> TC ()
checkClassTypes ty = resolveSyn ty >>= go
  where
    go (TySyn _ t) = go t
    go (TyForAll _ (TyQual _ t)) = go t
    go (TyInstFun c t) = do
      checkClassApp c
      go c
      go t
    go (TyConst _) = pure ()
    go (TyApp t1 t2) = go t1 >> go t2
    go (TyFun m t1 t2) = mapM_ go [m, t1, t2]
    go (TyVar _) = pure ()
    go (TyMetaV _) = pure ()
    go (TyMult _) = pure ()

-- | 'checkClassTypes' located at a written type.
checkClassTypesAt :: SrcSpan -> Ty -> TC ()
checkClassTypesAt loc ty = atLoc loc $ checkClassTypes ty

-- | Checks that a type is an application of a class.
checkClassApp :: Ty -> TC ()
checkClassApp ty = do
  ty' <- stripSyn <$> resolveSyn ty
  cenv <- asks tcClassEnv
  case ty' of
    TyCon n _ | M.member n cenv -> pure ()
    _ -> reportError $ NotAClass ty

stripSyn :: Ty -> Ty
stripSyn (TySyn _ t) = stripSyn t
stripSyn t = t

inferTopDecls ::
  Decls 'Renaming (LDecl 'Renaming)
  -> [Loc (Name, [S.TyBinder 'Renaming], [Loc (CDecl 'Renaming)])]
  -> [Loc (Name, [S.TyBinder 'Renaming], LTy 'Renaming)]
  -> [Loc (Name, [S.TyBinder 'Renaming], [ParamMode], [LTy 'Renaming], [Loc (Name, LTy 'Renaming)], [LDecl 'Renaming])] -- classes
  -> [Loc (Name, LTy 'Renaming, [LDecl 'Renaming])] -- instances
  -> [Loc (Name, [S.TyBinder 'Renaming], [LTy 'Renaming], LTy 'Renaming, [LExp 'Renaming])] -- effects
  -> [Loc (Name, LTy 'Renaming)] -- external values
  -> TC
      ( Decls 'TypeCheck (LDecl 'TypeCheck)
      , [(Name, PolyTy)]
      , [C.DDecl Name]
      , [C.TDecl Name]
      , CTypeTable
      , SynTable
      , ClassTable -- classes declared in this module
      , InstTable -- instances declared in this module, or generated by its effect declarations
      , [TypedDefault] -- default methods of the classes declared in this module
      , [TypedInstance] -- instances declared in this module
      , [TypedEffectInstance] -- instances generated by the effect declarations of this module
      )
inferTopDecls decls dataDecls typeDecls classDecls instDecls0 effectDecls externals = do
  -- kinds of the type-level declarations
  (declKinds, declsK) <-
    inferTyDeclKinds $
      [TDData l n bs cds | Loc l (n, bs, cds) <- dataDecls]
        ++ [TDSyn l n bs t | Loc l (n, bs, t) <- typeDecls]
        ++ [TDClass l c bs sups sigs | Loc l (c, bs, _, sups, sigs, _) <- classDecls]
        ++ [TDEffect l r bs hs t | Loc l (r, bs, hs, t, _) <- effectDecls]

  let synTable = M.fromList [(n, (vs, t)) | TKSyn n vs t <- declsK]
      typeDecls' = [C.TDecl n vs t | TKSyn n vs t <- declsK]

  -- data types and type synonyms
  withVars declKinds $ withSyns (M.toList synTable) $ do
    dataK <- forM [(n, vs, cons) | TKData n vs cons <- declsK] $ \(n, vs, cons) ->
      (n,vs,) <$> mapM (conTyOf n vs) cons
    let ctypeTable = M.fromList [(cn, cty) | (_, _, cs) <- dataK, (cn, cty, _) <- cs]
        dataDecls' = [C.DDecl n vs [core | (_, _, core) <- cs] | (n, vs, cs) <- dataK]

    withCons (M.toList ctypeTable) $ do
      -- classes
      let classesK = [(c, vs, sups, sigs) | TKClass c vs sups sigs <- declsK]
          defaultsOf c = [n | Loc _ (c', _, _, _, _, defs) <- classDecls, c' == c, Loc _ (DDef n _) <- defs]
          outParamsOf c = [i | Loc _ (c', _, ms, _, _, _) <- classDecls, c' == c, (i, OutParam) <- zip [0 ..] ms]
          classTable =
            M.fromList
              [ ( c
                , ClassInfo
                    { ciParams = vs
                    , ciOutParams = outParamsOf c
                    , ciSupers = map snd sups
                    , ciMethods = [(m, t) | (m, _, t) <- sigs]
                    , ciDefaults = defaultsOf c
                    }
                )
              | (c, vs, sups, sigs) <- classesK
              ]
      withClassesAndInstances classTable M.empty $ do
        -- fields of data constructors
        forM_ [cons | TKData _ _ cons <- declsK] $ \cons ->
          forM_ cons $ \con -> forM_ (conFieldTys con) (uncurry checkClassTypesAt)

        -- superclasses and method signatures
        forM_ classesK $ \(_, _, sups, sigs) -> do
          forM_ sups $ \(l, s) -> atLoc l $ do
            checkClassTypes s
            checkClassApp s
          forM_ sigs $ \(_, l, t) -> checkClassTypesAt l t

        let methodTys =
              [ (m, methodType c vs t)
              | (c, vs, _, sigs) <- classesK
              , (m, _, t) <- sigs
              ]

        -- instances
        instsChecked <- forM instDecls0 $ \d@(Loc _ (x, lty, _)) -> do
          ty <- convertWrittenTy lty
          hd <- instHead ty
          atLoc (location lty) $ do
            checkClassTypes ty
            checkClassApp hd
            checkInstVars ty hd
            checkOutParamVars hd
          pure $ case hd of
            TyCon c _ -> Just (d, (x, ty), c)
            _ -> Nothing
        let insts = catMaybes instsChecked
            instDecls = [d | (d, _, _) <- insts]
            instTys = [xt | (_, xt, _) <- insts]
            instClasses = [c | (_, _, c) <- insts]
            instTable = M.fromListWith M.union [(c, M.singleton x ty) | (_, (x, ty), c) <- insts]

        externalTys <- forM externals $ \(Loc l (x, lty)) -> atLoc l $ do
          ty <- convertWrittenTy lty
          checkClassTypesAt (location lty) ty
          pure (x, ty)

        -- instances generated by effect declarations
        effectInsts <-
          withClassesAndInstances M.empty instTable $
            withVars (methodTys ++ instTys ++ externalTys) $
              checkEffectDecls effectDecls declsK
        let effectInstTys = [(teName e, teType e) | e <- effectInsts]
            allInstTable =
              mergeInstTable
                (M.fromListWith M.union [(teClass e, M.singleton (teName e) (teType e)) | e <- effectInsts])
                instTable

        -- the generated instances first, so that an overlap is reported at a declared one
        imported <- asks tcInstEnv
        checkOverlaps imported $
          [(teName e, teType e, NoLoc, teClass e) | e <- effectInsts]
            ++ [(x, ty, l, c) | (Loc l _, (x, ty), c) <- insts]

        withClassesAndInstances M.empty allInstTable $
          withVars (methodTys ++ instTys ++ effectInstTys ++ externalTys) $ do
            -- superclass instances
            superDicts <- forM (zip instDecls instTys) $ \(Loc l (x, _, _), (_, ty)) ->
              atLoc l $ whenChecking (CheckingSuperclasses x) $ checkSuperInstances ty

            -- definitions
            (decls', nts, _) <- inferDecls True decls

            -- default methods and instance bodies
            (typedDefaults, typedInsts) <- withVars nts $ do
              typedDefaults <- fmap concat $
                forM classDecls $ \(Loc _ (c, _, _, _, _, defs)) ->
                  forM [(l, m, pcs) | Loc l (DDef m pcs) <- defs] $ \(l, m, pcs) -> do
                    let polyTy = fromMaybe (cannotHappen $ text "No method type for" <+> ppr m) (lookup m methodTys)
                    pcs' <- checkSigDef l m polyTy pcs
                    pure $ TypedDefault{tdMethod = m, tdClass = c, tdType = polyTy, tdClauses = pcs'}

              typedInsts <- forM (zip4 instDecls instTys instClasses superDicts) $
                \(Loc l (x, _, ids), (_, ty), c, (locals, sups)) -> do
                  (ms, defaulted) <- checkInstBodies l x ty ids
                  pure $
                    TypedInstance
                      { tiName = x
                      , tiType = ty
                      , tiClass = c
                      , tiLocals = locals
                      , tiSupers = sups
                      , tiMethods = ms
                      , tiDefaulted = defaulted
                      }
              pure (typedDefaults, typedInsts)

            reportLeftoverInstGoals
            return
              ( decls'
              , nts
                  ++ declKinds
                  ++ methodTys
                  ++ instTys
                  ++ effectInstTys
                  ++ externalTys
                  ++ [ (superProjName c i, superProjType c ci i)
                     | (c, ci) <- M.toList classTable
                     , i <- [0 .. length (ciSupers ci) - 1]
                     ]
                  ++ [(defaultName (tdMethod td), tdType td) | td <- typedDefaults]
              , dataDecls'
              , typeDecls'
              , ctypeTable
              , synTable
              , classTable
              , allInstTable
              , typedDefaults
              , typedInsts
              , effectInsts
              )
  where
    checkInstBodies l x ty ids = do
      cenv <- asks tcClassEnv
      hd <- instHead ty
      case hd of
        TyCon c _ | Just ci <- M.lookup c cenv -> do
          let defined = [(l', m, pcs) | Loc l' (DDef m pcs) <- ids]
          ms <- fmap catMaybes $
            forM defined $ \(l', m, pcs) ->
              case lookup m (ciMethods ci) of
                Nothing -> do
                  atLoc l' $ reportError $ NotAMethod x m
                  pure Nothing
                Just sigTy -> do
                  let polyTy =
                        fromMaybe
                          (cannotHappen $ text "Instance type not of the form {{H1}} -> ... -> C ts:" <+> ppr ty)
                          (instMethodType ty (ciParams ci) sigTy)
                  pcs' <- checkSigDef l' m polyTy pcs
                  pure $ Just (m, polyTy, pcs')
          let omitted = [m | (m, _) <- ciMethods ci, m `notElem` [m' | (_, m', _) <- defined]]
          forM_ omitted $ \m ->
            unless (m `elem` ciDefaults ci) $
              atLoc l $
                reportError $
                  MissingMethod x m
          pure (ms, filter (`elem` ciDefaults ci) omitted)
        _ -> pure ([], [])

    -- Returns the local instances and the superclass dictionaries of an instance.
    checkSuperInstances ty = do
      (_, TyQual _ instBody) <- skolemize ty
      instBody' <- normTy instBody
      let (hs, hd) = splitInstArrows instBody'
      ds <- mapM (const newGenName) hs
      let locals = zip ds hs
      cenv <- asks tcClassEnv
      dicts <- case hd of
        TyCon c ts | Just ci <- M.lookup c cenv ->
          forM (ciSupers ci) $ \s -> do
            g <- makeInstGoal locals (substTy (zip (ciParams ci) ts) s)
            solveInstGoals (ReportAtTopLevel True) [g]
            liftIO $ readIORef (instGoalRef g)
        _ -> pure []
      pure (locals, catMaybes dicts)

    instHead ty = stripSyn . go <$> resolveSyn ty
      where
        go (TySyn _ t) = go t
        go (TyForAll _ (TyQual _ t)) = go t
        go (TyInstFun _ t) = go t
        go t = t

    checkInstVars ty hd = case ty of
      TyForAll vs _ ->
        forM_ vs $ \v ->
          unless (v `elem` (freeTyVars hd :: [TyVar])) $
            reportError $
              InstVarNotInHead v hd
      _ -> pure ()

    checkOutParamVars hd = case hd of
      TyCon c ts -> do
        cenv <- asks tcClassEnv
        let (ins, outs) = splitClassArgs cenv c ts
            inVars = concatMap freeTyVars ins :: [TyVar]
        forM_ (nub (concatMap freeTyVars outs)) $ \v ->
          unless (v `elem` inVars) $
            reportError $
              OutParamVarNotInInputs v hd
      _ -> pure ()

    -- Instances of a class with output parameters must not overlap: search
    -- commits to the instance matching the other arguments.
    checkOverlaps imported own =
      forM_ (zip [0 :: Int ..] own) $ \(i, (x, ty, l, c)) -> do
        hd <- instHead ty
        cenv <- asks tcClassEnv
        case hd of
          TyCon _ ts | not (null (snd (splitClassArgs cenv c ts))) -> do
            let others =
                  [(y, t) | (j, (y, t, _, c')) <- zip [0 ..] own, j < i, c' == c]
                    ++ maybe [] M.toList (M.lookup c imported)
            ys <- filterM (\(_, t) -> instancesOverlap ty t) others
            unless (null ys) $
              atLoc l $
                reportError $
                  OverlappingInstances hd (x : map fst ys)
          _ -> pure ()

-- | The type and the Core form of a constructor of data type @n@ with parameters @vs@.
conTyOf :: Name -> [TyVar] -> ConK -> TC (Name, ConTy, (Name, [Name], [TyConstraint], [Ty]))
conTyOf n vs con = case con of
  ConKNormal cn fields -> do
    let tys = map snd fields
    pure (cn, ConTy vs [] [] [(t, TyMult One) | t <- tys] retTy, (cn, [], [], tys))
  ConKGADT cn (rloc, res) exs fields -> do
    res' <- stripSyn <$> resolveSyn res
    q <- case res' of
      TyCon n' us
        | n' == n && length us == length vs ->
            pure [TyEq (TyVar v) u | (v, u) <- zip vs us, u /= TyVar v]
      _ -> do
        atLoc rloc $ reportError $ BadConResult cn n res
        pure []
    let tyms = [(t, m) | ((_, t), m) <- fields]
    pure (cn, ConTy vs exs q tyms retTy, (cn, [x | BoundTv x _ <- exs], q, map fst tyms))
  where
    retTy = TyCon n (map TyVar vs)

conFieldTys :: ConK -> [(SrcSpan, Ty)]
conFieldTys (ConKNormal _ fields) = fields
conFieldTys (ConKGADT _ _ _ fields) = map fst fields

-- * Effect declarations

-- | Checks the effect declarations and makes the instances they generate.
checkEffectDecls ::
  [Loc (Name, [S.TyBinder 'Renaming], [LTy 'Renaming], LTy 'Renaming, [LExp 'Renaming])]
  -> [TyDeclK]
  -> TC [TypedEffectInstance]
checkEffectDecls effectDecls declsK = fmap concat $
  forM effectDecls $ \(Loc l (r, _, _, _, us)) ->
    case [(vs, hs, t) | TKEffect r' vs hs (_, t) <- declsK, r' == r] of
      [(vs, hs, t)] ->
        atLoc l $
          whenChecking (OtherContext (text "the effect declaration of" <+> ppr r)) $
            checkEffectDecl r vs hs t us
      _ -> cannotHappen $ text "checkEffectDecls: no kinds for" <+> ppr r

-- | Checks the declaration @effect {{hs}} -> r vs via t using us@.
checkEffectDecl :: Name -> [TyVar] -> [(SrcSpan, Ty)] -> Ty -> [LExp 'Renaming] -> TC [TypedEffectInstance]
checkEffectDecl r vs hs t us = do
  cenv <- asks tcClassEnv
  forM_ (effectClasses ++ arrowClasses) $ \c ->
    unless (M.member c cenv) $
      reportError (EffectNeedsClass c) >> abortTyping
  forM_ hs $ \(lh, h) -> atLoc lh $ checkClassApp h

  (_, TyQual _ packed) <- skolemize (forAllTy (foldr (TyInstFun . snd) (TyCon nameClassInternalArrowR [t]) hs))
  (hsSk, hd) <- splitInstArrows <$> normTy packed
  tSk <- case hd of
    TyCon _ [t'] -> pure t'
    _ -> cannotHappen $ text "checkEffectDecl: not an arrow class:" <+> ppr hd
  ds <- mapM (const newGenName) hsSk
  let locals = zip ds hsSk

  withLocalInsts locals $ do
    listed <- forM us $ \u -> atLoc (location u) $ do
      (c, u') <- checkUsing tSk u
      pure (c, (location u, u'))
    forM_ (zip [0 :: Int ..] listed) $ \(i, (c, (lu, _))) ->
      when (c `elem` map fst (take i listed)) $
        atLoc lu $
          reportError (EffectUsingTwice c) >> abortTyping
    let listedOf c = snd <$> lookup c listed

    arrow <- case listedOf nameClassInternalArrowR of
      Just e -> pure e
      Nothing -> case [(c, e) | (c, (_, e)) <- listed] of
        (c, e) : _ -> arrowField cenv c e
        [] -> do
          let goal = TyCon nameClassInternalArrowR [tSk]
          search locals goal >>= maybe (reportError (NoInstance goal) >> abortTyping) pure
    inv <- maybe (search locals (TyCon nameClassInternalInvertibleArrowR [tSk])) (pure . Just) (listedOf nameClassInternalInvertibleArrowR)
    pin <- maybe (search locals (TyCon nameClassInternalPinnableArrowR [tSk])) (pure . Just) (listedOf nameClassInternalPinnableArrowR)

    let effectInst = effectInstName r nameClassEffectR
        gen c args sups e =
          TypedEffectInstance
            { teName = effectInstName r c
            , teType = forAllTy (foldr (TyInstFun . snd) (TyCon c (TyCon r (map TyVar vs) : args)) hs)
            , teClass = c
            , teLocals = locals
            , teSupers = sups
            , teArrow = e
            }
    pure $
      gen nameClassEffectR [] [] arrow
        : gen nameClassLiftableEffectR [t] [effectInst] arrow
        : [gen nameClassInvertibleEffectR [] [effectInst] e | Just e <- [inv]]
        ++ [gen nameClassPinnableEffectR [] [effectInst] e | Just e <- [pin]]
  where
    effectClasses = [nameClassEffectR, nameClassLiftableEffectR, nameClassInvertibleEffectR, nameClassPinnableEffectR]
    arrowClasses = [nameClassInternalArrowR, nameClassInternalInvertibleArrowR, nameClassInternalPinnableArrowR]

    forAllTy ty
      | null vs = ty
      | otherwise = TyForAll vs (TyQual [] ty)

    -- An expression after using.
    checkUsing tSk u = do
      ((u', ty, _), goals) <- gatherInstGoals $ inferTyExpandM u omega
      ty' <- normTy ty
      case ty' of
        TyCon c [a] | c `elem` arrowClasses -> do
          tryUnify a tSk
          solveInstGoals (ReportAtTopLevel True) goals
          pure (c, u')
        _ -> reportError (EffectUsingNotArrow ty') >> abortTyping

    -- The InternalArrowR field of an instance of a subclass.
    arrowField cenv c e = case M.lookup c cenv of
      Just ci
        | Just i <- findIndex isArrowClass (ciSupers ci) ->
            let l = location e
            in  pure $ Loc l (App (Loc l (Var (superProjName c i, superProjType c ci i))) (ExplicitArg e))
      _ -> cannotHappen $ text "checkEffectDecl: no superclass InternalArrowR in" <+> ppr c
      where
        isArrowClass (TyCon c' _) = c' == nameClassInternalArrowR
        isArrowClass _ = False

    search locals goal = do
      g <- makeInstGoal locals goal
      res <- searchInstGoal g
      case res of
        SFound e gs -> do
          solveInstGoals (ReportAtTopLevel True) gs
          pure (Just e)
        SNoInstance _ -> pure Nothing
        SAmbiguous ty ns -> reportError (AmbiguousInstances ty ns) >> abortTyping
        STooDeep ty -> reportError (InstSearchTooDeep ty) >> abortTyping
        SStuck -> reportError (AmbiguousInstGoal goal) >> abortTyping

-- * Kinds of type-level declarations

-- | A written data type, synonym, class or effect declaration.
data TyDecl
  = TDData !SrcSpan !Name ![S.TyBinder 'Renaming] ![Loc (CDecl 'Renaming)]
  | TDSyn !SrcSpan !Name ![S.TyBinder 'Renaming] !(LTy 'Renaming)
  | TDClass !SrcSpan !Name ![S.TyBinder 'Renaming] ![LTy 'Renaming] ![Loc (Name, LTy 'Renaming)]
  | -- | effect, parameters, hypotheses, the type after via
    TDEffect !SrcSpan !Name ![S.TyBinder 'Renaming] ![LTy 'Renaming] !(LTy 'Renaming)

-- | A type-level declaration converted with its kinds fixed.
data TyDeclK
  = -- | data type, parameters, constructors
    TKData !Name ![TyVar] ![ConK]
  | -- | synonym, parameters, body
    TKSyn !Name ![TyVar] !Ty
  | -- | class, parameters, superclasses, method signatures
    TKClass !Name ![TyVar] ![(SrcSpan, Ty)] ![(Name, SrcSpan, Ty)]
  | -- | effect, parameters, hypotheses, the type after via
    TKEffect !Name ![TyVar] ![(SrcSpan, Ty)] !(SrcSpan, Ty)

-- | A converted constructor: normal, or GADT-style (result, existentials, fields with multiplicities).
data ConK
  = ConKNormal !Name ![(SrcSpan, Ty)]
  | ConKGADT !Name !(SrcSpan, Ty) ![TyVar] ![((SrcSpan, Ty), Ty)]

tyDeclName :: TyDecl -> Name
tyDeclName (TDData _ n _ _) = n
tyDeclName (TDSyn _ n _ _) = n
tyDeclName (TDClass _ n _ _ _) = n
tyDeclName (TDEffect _ n _ _ _) = n

tyDeclBinders :: TyDecl -> [S.TyBinder 'Renaming]
tyDeclBinders (TDData _ _ bs _) = bs
tyDeclBinders (TDSyn _ _ bs _) = bs
tyDeclBinders (TDClass _ _ bs _ _) = bs
tyDeclBinders (TDEffect _ _ bs _ _) = bs

-- | The type-level names a declaration refers to.
tyDeclRefs :: TyDecl -> [Name]
tyDeclRefs d = nub $ concatMap surfaceTyConNames $ case d of
  TDData _ _ _ cds -> concat [conTys cd | Loc _ cd <- cds]
  TDSyn _ _ _ t -> [t]
  TDClass _ _ _ sups sigs -> sups ++ [t | Loc _ (_, t) <- sigs]
  TDEffect _ _ _ hs t -> hs ++ [t]
  where
    conTys (NormalC _ tys) = tys
    conTys (GeneralC _ t) = [t]

surfaceTyConNames :: LTy 'Renaming -> [Name]
surfaceTyConNames (Loc _ ty) = case ty of
  S.TVar _ -> []
  S.TCon c -> [c]
  S.TApp t1 t2 -> surfaceTyConNames t1 ++ surfaceTyConNames t2
  S.TParens t -> surfaceTyConNames t
  S.TArr m t1 t2 -> concatMap surfaceTyConNames [m, t1, t2]
  S.TInstArr c t -> surfaceTyConNames c ++ surfaceTyConNames t
  S.TForall _ t -> surfaceTyConNames t
  S.TKind t _ -> surfaceTyConNames t
  S.TQual cs t -> concatMap conNames cs ++ surfaceTyConNames t
  S.TMult _ -> []
  where
    conNames (S.MSub ts1 ts2) = concatMap surfaceTyConNames (ts1 ++ ts2)
    conNames (S.TyEq t1 t2) = surfaceTyConNames t1 ++ surfaceTyConNames t2

inferTyDeclKinds :: [TyDecl] -> TC ([(Name, Kind)], [TyDeclK])
inferTyDeclKinds ds =
  go $ map flattenSCC $ stronglyConnComp [(d, tyDeclName d, tyDeclRefs d) | d <- ds]
  where
    go [] = pure ([], [])
    go (grp : grps) = do
      (ks, rs) <- inferTyDeclGroup grp
      let syns = [(n, (vs, t)) | TKSyn n vs t <- rs]
      (ks', rs') <- withVars ks $ withSyns syns $ go grps
      pure (ks ++ ks', rs ++ rs')

inferTyDeclGroup :: [TyDecl] -> TC ([(Name, Kind)], [TyDeclK])
inferTyDeclGroup grp = do
  heads <- forM grp $ \d -> do
    vs <- mapM binderTyVar (tyDeclBinders d)
    res <- case d of
      TDSyn {} -> newMetaKind
      TDEffect {} -> pure (arrKi typeKi typeKi)
      _ -> pure typeKi
    pure (d, vs, res, foldr (arrKi . tyVarKind) res vs)
  let nameKinds = [(tyDeclName d, k) | (d, _, _, k) <- heads]
  rs <- withVars nameKinds $ forM heads $ \(d, vs, res, _) -> inferTyDeclBody d vs res
  nameKinds' <- forM nameKinds $ \(n, k) -> (n,) <$> zonkDefaultKind k
  rs' <- mapM zonkTyDeclK rs
  pure (nameKinds', rs')

inferTyDeclBody :: TyDecl -> [TyVar] -> Kind -> TC TyDeclK
inferTyDeclBody d vs res = case d of
  TDData _ n _ cds -> TKData n vs <$> mapM (inferCon . unLoc) cds
  TDSyn _ n _ rhs -> do
    (t, k) <- ty2ty env rhs
    expectKind rhs t k res
    pure $ TKSyn n vs t
  TDClass _ c _ sups sigs -> do
    sups' <- forM sups $ \s -> (location s,) <$> ty2tyAt env typeKi s
    sigs' <- forM sigs $ \(Loc _ (m, t)) -> (m,location t,) <$> ty2tyAt env typeKi t
    pure $ TKClass c vs sups' sigs'
  TDEffect _ r _ hs t -> do
    hs' <- forM hs $ \h -> (location h,) <$> ty2tyAt env typeKi h
    t' <- ty2tyAt env (arrKi typeKi (arrKi typeKi typeKi)) t
    pure $ TKEffect r vs hs' (location t, t')
  where
    env = M.fromList [(x, v) | v@(BoundTv x _) <- vs]

    inferCon (NormalC cn tys) =
      ConKNormal cn <$> forM tys (\t -> (location t,) <$> ty2tyAt env typeKi t)
    inferCon (GeneralC cn sig) = do
      -- forall exs. t1 # m1 -> ... -> tk # mk -> T u1 ... un
      (exs, env', sigBody) <- peelForalls [] env sig
      let (fields, result) = splitArrows sigBody
      fields' <- forM fields $ \(t, m) -> do
        t' <- ty2tyAt env' typeKi t
        m' <- ty2tyAt env' multKi m
        pure ((location t, t'), m')
      result' <- ty2tyAt env' typeKi result
      pure $ ConKGADT cn (location result, result') (reverse exs) fields'

    peelForalls exs e lty = case unLoc (S.stripTParens lty) of
      S.TForall b t -> do
        v <- binderTyVar b
        peelForalls (v : exs) (M.insert (S.tyBinderName b) v e) t
      _ -> pure (exs, e, lty)

    splitArrows lty = case unLoc (S.stripTParens lty) of
      S.TArr m t1 t2 -> let (fs, r) = splitArrows t2 in ((t1, m) : fs, r)
      _ -> ([], lty)

zonkTyDeclK :: TyDeclK -> TC TyDeclK
zonkTyDeclK (TKData n vs cons) = TKData n <$> mapM zonkTyVarKind vs <*> mapM zonkCon cons
  where
    zonkCon (ConKNormal cn fs) = ConKNormal cn <$> mapM zonkLoc fs
    zonkCon (ConKGADT cn r exs fs) =
      ConKGADT cn <$> zonkLoc r <*> mapM zonkTyVarKind exs <*> mapM (\(f, m) -> (,) <$> zonkLoc f <*> zonkKinds m) fs
    zonkLoc (l, t) = (l,) <$> zonkKinds t
zonkTyDeclK (TKSyn n vs t) = TKSyn n <$> mapM zonkTyVarKind vs <*> zonkKinds t
zonkTyDeclK (TKClass c vs sups sigs) =
  TKClass c
    <$> mapM zonkTyVarKind vs
    <*> mapM (\(l, t) -> (l,) <$> zonkKinds t) sups
    <*> mapM (\(m, l, t) -> (m,l,) <$> zonkKinds t) sigs
zonkTyDeclK (TKEffect r vs hs (l, t)) =
  TKEffect r
    <$> mapM zonkTyVarKind vs
    <*> mapM (\(l', h) -> (l',) <$> zonkKinds h) hs
    <*> ((l,) <$> zonkKinds t)

inferMutual ::
  Bool --
  -> [LDecl 'Renaming]
  -> TC ([LDecl 'TypeCheck], [(Name, PolyTy)], UseMap)
inferMutual isTopLevel decls = do
  let names = [n | Loc _ (DDef n _) <- decls]
  let defs = [(loc, n, pcs) | Loc loc (DDef n pcs) <- decls]
  sigMap <- fmap M.fromList $
    forM [(n, t) | Loc _ (DSig _ n t) <- decls] $ \(n, t) -> do
      ty <- convertWrittenTy t
      checkClassTypesAt (location t) ty
      pure (n, ty)

  (nts0g, umap) <- pushLevel $ do
    tys <- forM names $ \n -> case M.lookup n sigMap of
      Just t -> pure t
      Nothing -> newMetaTy

    fmap gatherU $ withVars (zip names tys) $ forM defs $ \(loc, n, pcs) -> atLoc loc $ do
      ((entry, umap), goals) <- gatherInstGoals $
        case M.lookup n sigMap of
          Nothing -> do
            bodyTy <- newMetaTy
            (args, resTy) <- alignPatsTy (firstPats pcs) bodyTy
            ((pcs', umap), cs) <- gatherConstraint $ checkTyPCs loc args resTy pcs
            pure ((n, loc, Left (cs, bodyTy), pcs'), raiseUse omega umap)
          Just polyTy -> do
            -- defer escape check
            (pcs', umap, (skVars, given, cs)) <- checkSigDefBody loc polyTy pcs
            pure ((n, loc, Right (skVars, polyTy, given, cs), pcs'), raiseUse omega umap)
      pure ((entry, goals), umap)

  let (nts0, goalss) = unzip nts0g

  forM_ (zip nts0 goalss) $ \((_, _, tt, _), goals) ->
    solveInstGoals
      ( if isTopLevel
          then ReportAtTopLevel (either (const False) (const True) tt)
          else PostponeOutward
      )
      goals

  let skVarss = [(n, loc, sks, polyTy) | (n, loc, Right (sks, polyTy, _, _), _) <- nts0]

  nts1 <- forM nts0 $ \(n, loc, tt, pcs') -> atLoc loc $ case tt of
    Left (cs, bodyTy) -> do
      csOrig <- readConstraint
      setConstraint cs

      -- NB: No type variables exacpe in the useMap so using emptyUseMap is OK.
      polyTy <- tryGeneralizeTy isTopLevel bodyTy emptyUseMap

      do csCurr <- readConstraint; setConstraint (csCurr ++ csOrig)
      pure (n, loc, polyTy, pcs')
    Right (_, polyTy, given, cs) -> do
      finishSigDef isTopLevel n polyTy given cs
      pure (n, loc, polyTy, pcs')

  tyVars <- freeTyVars <$> mapM (\(_, _, ty, _) -> zonkType ty) nts1

  forM_ skVarss $ \(n, loc, skVars, polyTy) -> do
    let escaped = filter (`elem` tyVars) skVars
    unless (null escaped) $
      atLoc loc $
        reportError $
          CannotHavePolyTy polyTy escaped

  let decls' = [Loc loc (DDef (n, ty) pcs') | (n, loc, ty, pcs') <- nts1]
  let binds' = [(n, ty) | (n, _, ty, _) <- nts1]

  pure (decls', binds', umap)
  where
    -- --  let nes = [ (n,e) | Loc _ (DDef n _) <- decls ]
    -- let ns = [n | Loc _ (DDef n _) <- decls]
    -- let defs = [(loc, n, pcs) | Loc loc (DDef n pcs) <- decls]
    -- let sigMap = M.fromList [(n, ty2ty t) | Loc _ (DSig n t) <- decls]

    -- -- save current constraint at the point
    -- csOrig <- readConstraint
    -- setConstraint []

    -- (nts0, umap) <- pushLevel $ do
    --   tys <-
    --     forM
    --       ns
    --       ( \n -> case M.lookup n sigMap of
    --           Just t -> return t
    --           Nothing -> newMetaTy
    --       )
    --   (nts0, umap) <- fmap gatherU $ withVars (zip ns tys) $ forM defs $ \(loc, n, pcs) -> do
    --     -- body's type
    --     ty <- newMetaTy
    --     -- argument's multiplicity
    --     qs <- mapM (const newMetaTy) [1 .. numPatterns pcs]

    --     (pcs', umap) <- gatherAltUC =<< mapM (flip (checkTyPC loc qs) ty) pcs

    --     -- type of n in the environment
    --     tyE <- askType loc n

    --     unless (M.member n sigMap) $
    --       -- unify the body type and returned type
    --       atLoc loc $
    --         tryUnify ty tyE

    --     -- cut the current constraint
    --     cs <- readConstraint
    --     setConstraint []

    --     return ((n, loc, ty, cs, pcs'), raiseUse omega umap)

    --   return (nts0, umap)

    -- nts1 <- forM nts0 $ \(n, loc, ty, cs, pcs') -> do
    --   csO <- readConstraint
    --   -- Assuming that the current constraint is empty
    --   setConstraint cs

    --   res <- case M.lookup n sigMap of
    --     Nothing -> do
    --       -- NB: No type variables exacpe in the useMap so using emptyUseMap is OK.
    --       polyTy <- tryGeneralizeTy isTopLevel ty emptyUseMap
    --       return (n, loc, polyTy, pcs')
    --     Just sigTy -> do
    --       -- if a function comes with a signature, we check that its inferred type is more polymorphic than
    --       -- the signature
    --       checkGeneralizeTy loc isTopLevel ty emptyUseMap sigTy
    --       return (n, loc, sigTy, pcs')

    --   do
    --     cs' <- readConstraint
    --     setConstraint (csO ++ cs')
    --   return res

    -- let decls' = [Loc loc (DDef (n, ty) pcs') | (n, loc, ty, pcs') <- nts1]
    -- let binds' = [(n, ty) | (n, _, ty, _) <- nts1]

    -- -- restore the original constraint
    -- do
    --   cs' <- readConstraint
    --   setConstraint (csOrig ++ cs')

    -- return (decls', binds', umap)

    gatherU [] = ([], M.empty)
    gatherU ((x, u) : ts) =
      let (xs, u') = gatherU ts
      in  (x : xs, mergeUseMap u u')

    -- gatherC [] = ([],[])
    -- gatherC ((x,c):ts) =
    --   let (xs, c') = gatherC ts
    --   in (x:xs, c++c')

    -- gatherUC :: [(a,UseMap,[b])] -> ([a], UseMap, [b])
    -- gatherUC [] = ([], M.empty, [])
    -- gatherUC ((x,u,c):ts) =
    --   let (xs, u',c') = gatherUC ts
    --   in  (x:xs, mergeUseMap u u', c ++ c')


firstPats :: [([LPat p], Clause p)] -> [LPat p]
firstPats ((ps, _) : _) = ps
firstPats _ = error "Cannot happen."

-- | Checks a clause of a definition against the slots and the result type.
-- | Checks the clauses of a definition.
checkTyPCs ::
  SrcSpan
  -> [Slot]
  -> BodyTy
  -> [([LPat 'Renaming], Clause 'Renaming)]
  -> TC ([([LPat 'TypeCheck], Clause 'TypeCheck)], UseMap)
checkTyPCs loc slots resTy pcs = do
  res@(pcs', _) <- gatherAltUC =<< mapM (checkTyPC loc slots resTy) pcs
  checkRevStarGroups [(makeTuplePatS ps, Just (fromMaybe loc (locPS ps))) | (ps, _) <- pcs']
  pure res

checkTyPC ::
  SrcSpan
  -> [Slot]
  -> BodyTy
  -> ([LPat 'Renaming], Clause 'Renaming)
  -> TC (([LPat 'TypeCheck], Clause 'TypeCheck), UseMap)
checkTyPC loc slots resTy (ps0, c) = atLoc loc $ do
  (ps, muls, tys, locals) <- expandSlots slots ps0

  ((c', umap), ps', bind) <- withLocalInsts locals $ withRevStarGoal ps0 $ \mm -> checkPatsTyK ps muls (map Check tys) $ do
    when (any hasPRev ps) $ void $ ensureRevTy resTy
    forM_ mm $ \m -> ensureInEffect m resTy
    checkClauseTy c (Check resTy)

  let umap' = raiseUse omega umap

  let xqs = map (\(x, _, q) -> (x, q)) bind

  atLocMaybe (locPS ps) $ constrainVars xqs umap
  return ((ps', c'), foldr (M.delete . fst) umap' xqs)

-- | Checks the clauses of a definition with a signature, leaving its constraints unsolved.
checkSigDefBody ::
  SrcSpan
  -> PolyTy
  -> [([LPat 'Renaming], Clause 'Renaming)]
  -> TC ([([LPat 'TypeCheck], Clause 'TypeCheck)], UseMap, ([TyVar], [TyConstraint], [InferredConstraint]))
checkSigDefBody loc polyTy pcs = do
  (skVars, TyQual given bodyTy) <- skolemize polyTy

  (args, resTy) <- alignPatsTy (firstPats pcs) bodyTy
  ((pcs', umap), cs) <- gatherConstraint $ checkTyPCs loc args resTy pcs

  pure (pcs', umap, (skVars, given, cs))

-- | Checks a default method or an instance body against its type.
checkSigDef ::
  SrcSpan
  -> Name
  -> PolyTy
  -> [([LPat 'Renaming], Clause 'Renaming)]
  -> TC TypedClauses
checkSigDef loc n polyTy pcs = atLoc loc $ do
  ((pcs', _, (_, given, cs)), goals) <- pushLevel $ gatherInstGoals $ checkSigDefBody loc polyTy pcs
  solveInstGoals (ReportAtTopLevel True) goals
  finishSigDef True n polyTy given cs
  pure pcs'

-- | The type of a method body in an instance.
instMethodType :: Ty -> [TyVar] -> Ty -> Maybe PolyTy
instMethodType instTy params sigTy =
  case splitInstArrows instBody of
    (hs, TyCon _ ts) ->
      let tbl = zip params ts
      in  Just $
            TyForAll
              (as ++ bs)
              (TyQual (cs0 ++ map (substTyC tbl) cs) (foldr TyInstFun (substTy tbl t) hs))
    _ -> Nothing
  where
    (as, cs0, instBody) = splitPoly instTy
    (bs, cs, t) = splitPoly (mapBoundTv shift sigTy)

    splitPoly (TyForAll vs (TyQual qs ty)) = (vs, qs, ty)
    splitPoly ty = ([], [], ty)

    offset = maximum (-1 : alphaIndices instTy) + 1
    shift v@(BoundTv (Alpha i nb) k) | v `notElem` params = BoundTv (Alpha (i + offset) nb) k
    shift v = v

splitInstArrows :: Ty -> ([Ty], Ty)
splitInstArrows (TyInstFun h t) = first (h :) (splitInstArrows t)
splitInstArrows t = ([], t)

-- | Renames every bound type variable, including binders.
mapBoundTv :: (TyVar -> TyVar) -> Ty -> Ty
mapBoundTv f = go
  where
    go (TyVar v) = TyVar (f v)
    go (TyConst c) = TyConst c
    go (TyApp t1 t2) = TyApp (go t1) (go t2)
    go (TyFun m t1 t2) = TyFun (go m) (go t1) (go t2)
    go (TyInstFun c t) = TyInstFun (go c) (go t)
    go (TyMetaV m) = TyMetaV m
    go (TyForAll vs (TyQual qs ty)) = TyForAll (map f vs) (TyQual (map goC qs) (go ty))
    go (TySyn o u) = TySyn (go o) (go u)
    go (TyMult m) = TyMult m
    goC (MSub t1 ts) = MSub (go t1) (map go ts)
    goC (TyEq t1 t2) = TyEq (go t1) (go t2)

-- | The 'Alpha' indices of the type variables in a type, including binders.
alphaIndices :: Ty -> [Int]
alphaIndices = go
  where
    go (TyVar v) = tv v
    go (TyConst _) = []
    go (TyApp t1 t2) = go t1 ++ go t2
    go (TyFun m t1 t2) = go m ++ go t1 ++ go t2
    go (TyInstFun c t) = go c ++ go t
    go (TyMetaV _) = []
    go (TyForAll vs (TyQual qs ty)) = concatMap tv vs ++ concatMap goC qs ++ go ty
    go (TySyn o u) = go o ++ go u
    go (TyMult _) = []
    goC (MSub t1 ts) = concatMap go (t1 : ts)
    goC (TyEq t1 t2) = go t1 ++ go t2
    tv (BoundTv (Alpha i _) _) = [i]
    tv _ = []

-- | Solves the constraints of a definition with a signature under the given ones.
finishSigDef :: Bool -> Name -> PolyTy -> [TyConstraint] -> [InferredConstraint] -> TC ()
finishSigDef isTopLevel n polyTy given cs = do
  do
    cs' <- mapM zonkTypeIC cs
    debugPrint 3 $ text "inferMutual:" <+> align (vsep [text "Given: " <> ppr given, text "Wanted: " <> ppr cs'])

  currentTcLevel <- askCurrentTcLevel
  invisibleMetaVars <-
    filterM
      ( \m -> do
          lv <- readTcLevelMv m
          return $ lv > currentTcLevel
      )
      (nub $ metaTyVars cs)

  whenChecking (CheckingType n polyTy) $
    if isTopLevel
      then do
        -- if this is called in the top level cs must be solved at this point
        csRes <- solveInferredConstraint True invisibleMetaVars given cs
        unless (null csRes) $
          reportError $
            ImplicationCheckFail invisibleMetaVars given csRes
      else
        if null given
          then do csCurr <- readConstraint; setConstraint (cs ++ csCurr)
          else addImpConstraint invisibleMetaVars given cs

-- checkTyPC loc qs (ps, c) expectedTy = atLoc loc $ do
--   muls <- mapM ty2mult qs
--   tys <- mapM (const newMetaTy) ps
--   retTy <- newMetaTy

--   -- (ps', bind) <- checkPatsTy ps muls tys
--   -- (c', umap) <- withVars [ (n,t) | (n,t,_) <- bind ] $ checkClauseTy c retTy

--   ((c', umap), ps', bind) <- checkPatsTyK ps muls tys $ do
--     when (any hasPRev ps) $ void $ ensureRevTy retTy
--     checkClauseTy c retTy

--   tryUnify (foldr (uncurry tyarr) retTy $ zip qs tys) expectedTy

--   let umap' = raiseUse omega umap

--   let xqs = map (\(x, _, q) -> (x, q)) bind

--   atLocMaybe (locPS ps) $ constrainVars xqs umap
--   return ((ps', c'), foldr (M.delete . fst) umap' xqs)

checkClauseTy :: Clause 'Renaming -> Expected BodyTy -> TC (Clause 'TypeCheck, UseMap)
checkClauseTy (Clause e ws wi) expectedTy = do
  (ws', bind, umap) <- inferDecls False ws
  withVars bind $ do
    (e', umapE) <- checkTy e expectedTy
    (wi', umapWi) <- case wi of
      Just ewi -> do
        ty <- atLoc (location e) $ expectRevTy expectedTy
        (ewi', umapWi) <- checkTyM ewi (Check (ty *-> boolTy)) omega
        return (Just ewi', umapWi)
      Nothing -> return (Nothing, M.empty)
    return (Clause e' ws' wi', umap `mergeUseMap` umapE `mergeUseMap` umapWi)

-- tryCheckMoreGeneral :: MonadTypeCheck m => SrcSpan -> Ty -> Ty -> m ()
-- tryCheckMoreGeneral loc ty1 ty2 = -- do
--   -- cl <- currentLevel
--   -- debugPrint 2 $ text "tryCheckMoreGeneral is called" <+> brackets (ppr cl) <+> text "to check" </>
--   --                ppr ty1 <+> text "<=" <+> ppr ty2
--   -- liftIO $ print $ red $ group $ text "Checking" <+> align (ppr ty1 <+>  text "is more general than" <> line <> ppr ty2)
--   whenChecking (CheckingMoreGeneral ty1 ty2) $ pushLevel $ checkMoreGeneral loc ty1 ty2

-- -- todo: delay implication checking until

-- checkMoreGeneral :: MonadTypeCheck m => SrcSpan -> PolyTy -> PolyTy -> m ()
-- checkMoreGeneral loc polyTy1 polyTy2@(TyForAll _ _) = do
--   -- liftIO $ print $ hsep [ text "Signature:", ppr polyTy2 ]
--   -- liftIO $ print $ hsep [ text "Inferred: ", ppr polyTy1 ]
--   (skolemTyVars, ty2) <- skolemize polyTy2

--   -- cl <- currentLevel
--   -- debugPrint 2 $ text "check starts" <+> brackets (ppr cl)

--   -- liftIO $ print $ hsep [ text "Skolemized sig:", ppr ty2 ]

--   checkMoreGeneral2 loc polyTy1 ty2
--   escapedTyVars <- freeTyVars <$> zonkType polyTy1

--   let badTyVars = filter (`elem` escapedTyVars) skolemTyVars
--   unless (null badTyVars) $
--     reportError $ Other $ D.group $
--       D.hcat [ D.text "The inferred type",
--                D.nest 2 (D.line D.<> D.dquotes (D.align $ ppr polyTy1)),
--                D.line <> D.text "is not polymorphic enough for:",
--                D.nest 2 (D.line D.<> D.dquotes (D.align $ ppr polyTy2)) ]

-- checkMoreGeneral loc polyTy1 ty = checkMoreGeneral2 loc polyTy1 (TyQual [] ty)

-- checkMoreGeneral2 :: MonadTypeCheck m => SrcSpan -> Ty -> QualTy -> m ()
-- checkMoreGeneral2 loc polyTy1@(TyForAll _ _) ty2 = do

--   -- -- it could be possible that the function is called
--   -- -- polyTy that can contain meta type variables.
--   let origVars = metaTyVars [polyTy1]

--   TyQual cs ty1 <- instantiateQ polyTy1
--   checkMoreGeneral3 loc origVars (TyQual cs ty1) ty2

-- checkMoreGeneral2 loc ty1 ty2 = checkMoreGeneral3 loc (metaTyVars [ty1]) (TyQual [] ty1) ty2

-- checkMoreGeneral3 :: MonadTypeCheck m => SrcSpan -> [MetaTyVar] -> QualTy -> QualTy -> m ()
-- checkMoreGeneral3 loc origVars (TyQual cs1 ty1) (TyQual cs2 ty2) = atLoc loc $ do
--   atLoc loc $ unify ty1 ty2

--   -- liftIO $ print $ red $ group $ text "Checking mono type" <+> align (ppr (TyQual cs1 ty1) <+>  text "is more general than" <> line <> ppr (TyQual cs2 ty2))
--   checkImplicationD origVars cs2 cs1

-- checkImplicationD :: MonadTypeCheck m => [MetaTyVar] -> [TyConstraint] -> [TyConstraint] -> m ()
-- checkImplicationD origVars csGiven csWanted = do
--   cs1' <- simplifyConstraints =<< mapM zonkTypeC csWanted
--   cs2' <- simplifyConstraints =<< mapM zonkTypeC csGiven

--   let cs1'' = filter (not . (`elem` cs2')) cs1'

--   let undetermined = metaTyVars (cs1'' ++ cs2') \\ origVars
--   -- undetermined <- filterM (\mv -> readTcLevelMv mv >>= \i -> return (i >= cLevel)) $ metaTyVarsC (cs1''++cs2')

--   let cs1''' = eliminateExistential undetermined cs1''

--   check undetermined cs2' cs1'''
--   where
--     -- NB: The type signature matters here.
--     check :: MonadTypeCheck m => [MetaTyVar] -> [TyConstraint] -> [TyConstraint] -> m ()
--     check undetermined given wanted = do
--       -- g <- simplifyConstraints =<< mapM zonkTypeC given
--       -- w <- simplifyConstraints =<< mapM zonkTypeC wanted

--       g0 <- mapM zonkTypeC given
--       w0 <- mapM zonkTypeC wanted

--       -- We skip the trivial case.
--       unless (null w0) $ do
--         cLevel <- currentLevel
--         lv <- lvToCheck g0 w0

--         if lv == cLevel || lv == maxBound
--           then do -- We are ready for checking
--           g <- simplifyConstraints g0
--           w <- simplifyConstraints w0

--           let prop = toFormula g .&&. SAT.neg (toFormula w)
--           debugPrint 2 $ nest 2 $
--             text "Implicating Check:" <> brackets (ppr cLevel) <> line <>
--             vcat [text "Wanted:" <+> ppr w,
--                   text "Given: " <+> ppr g,
--                   text "EVars: " <+> ppr undetermined,
--                   text "Prop:  " <+> ppr prop]

--           case SAT.sat prop of
--             Nothing -> return ()
--             Just bs ->
--               reportError $ Other $ D.group $
--               vcat [ hsep [pprC csGiven, text "does not imply", pprC csWanted]
--                      <> (if null undetermined then empty
--                          else line <> text "with any choice of" <+> ppr undetermined),
--                      nest 2 (vcat [ text "a concrete counter example:",
--                                     vcat (map pprS bs) ]) ]
--           else do -- We are not ready to check the implication as there are undetermined variables.
--           debugPrint 4 $ red $ text "Check:" <+> ppr g0 <+> text "=>" <+> ppr w0 <+> text "is deferred" <+> ppr cLevel <+> text "-->" <+> ppr lv
--           defer $ SuspendedCheck (check undetermined g0 w0)

--     -- freeTyVarsC cs = concat <$> mapM (\(MSub m ms) -> freeTyVars (m:ms)) cs

--     lvToCheck :: MonadTypeCheck m => [TyConstraint] -> [TyConstraint] -> m TcLevel
--     lvToCheck cs1 cs2 = tcLevel (cs1 ++ cs2)

--     pprS (x, b) = ppr x <+> text "=" <+> text (if b then "Omega" else "One")
--     pprC = parens . hsep . punctuate comma . map ppr

quantify :: [MetaTyVar] -> QualTy -> TC PolyTy
quantify mvs0 ty0 = do
  -- debugPrint 2 $ red $ text "Simpl:" <+> align (group (ppr (mvs0, ty0)) <> line <> text "-->" <> line <> group (ppr (mvs, ty)))
  -- liftIO $ print $ red $ "Generalization:" <+> ppr (zip mvs newBinders)

  (mvs, ty) <- do
    let TyQual cs0 t0 = ty0
        visibleVars = nub $ metaTyVars [t0] ++ concatMap gatherMvInTyEq cs0
        invisibles = mvs0 \\ visibleVars
    cs <- eliminateExistentialL invisibles cs0
    return (mvs0 \\ invisibles, TyQual cs t0)

  let usedNames = [n | BoundTv n _ <- bindersQ ty]
      newNames = take (length mvs) $ allFancyNames \\ usedNames

  newBinders <- forM (zip mvs newNames) $ \(mv, n) -> do
    k <- zonkType (metaKind mv)
    pure $ BoundTv n (defaultKind k)

  forM_ (zip mvs newBinders) $
    \(mv, tyv) -> writeTyVar mv (TyVar tyv)
  ty' <- zonkTypeQ ty
  return $ TyForAll newBinders ty'
  where
    gatherMvInTyEq (TyEq t1 t2) = metaTyVars [t1, t2]
    gatherMvInTyEq _ = []

    binders (TyForAll bs t) = bs ++ bindersQ t
    binders (TyConst _) = []
    binders (TyApp t1 t2) = binders t1 ++ binders t2
    binders (TyFun m t1 t2) = binders m ++ binders t1 ++ binders t2
    binders (TyInstFun c t) = binders c ++ binders t
    binders (TyVar _) = []
    binders (TySyn t _) = binders t
    binders (TyMetaV _) = []
    binders (TyMult _) = []

    bindersQ (TyQual cs t) = concatMap bindersC cs ++ binders t

    bindersC (MSub t1 ts2) = binders t1 ++ concatMap binders ts2
    bindersC (TyEq t1 t2) = binders t1 ++ binders t2

allFancyNames :: [Name]
allFancyNames =
  map (Local . User) $
    [[x] | x <- ['a' .. 'z']]
      ++ [x : show i | i <- [1 :: Integer ..], x <- ['a' .. 'z']]
