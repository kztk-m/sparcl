{-# LANGUAGE ConstraintKinds #-}

module Language.Sparcl.Typing.TCMonad where

import Data.List (foldl')
import Data.Map (Map)
import qualified Data.Map as M
import Data.Map.Merge.Lazy as M
import Data.Sequence (Seq)
import qualified Data.Sequence as Seq

import Data.Semigroup (Max (..), Min (..))

import Data.Foldable (toList)
import Data.IORef

import Text.Printf

import Control.Monad
import Control.Monad.Reader

-- import Control.Monad.Except
-- import Control.Exception (evaluate, Exception, throw, catch)
import Control.Monad.Catch

import Language.Sparcl.DebugPrint
import Language.Sparcl.Exception
import Language.Sparcl.Multiplicity
import Language.Sparcl.Name
import Language.Sparcl.Pass
import Language.Sparcl.Pretty hiding ((<$>))
import qualified Language.Sparcl.Pretty as D
import Language.Sparcl.SrcLoc
import qualified Language.Sparcl.Surface.Syntax as S
import Language.Sparcl.Typing.Type

import Data.Maybe (isNothing)
import Data.String (IsString (fromString))
import GHC.Stack
import System.Clock

data AbortTyping = AbortTyping
  deriving Show
instance Exception AbortTyping

data MCContext = MCLinearity | MCUnrestrictedness | MCUnknown

data WhenChecking
  = CheckingEquality !Ty !Ty
  | CheckingConstraint ![TyConstraint]
  | CheckingMoreGeneral !Ty !Ty
  | CheckingMultiplicities Name MCContext ![Ty] ![Ty]
  | CheckingType Name !Ty
  | CheckingSuperclasses Name -- instance name
  | OtherContext !Doc
  | CheckingNone

data TypeError = TypeError !(Maybe SrcSpan) (Maybe Doc) ![S.LExp 'Renaming] !WhenChecking !ErrorDetail

data ErrorDetail
  = UnMatchTy !Ty !Ty
  | OccurrenceCheck !MetaTyVar !Ty
  | MultipleUse !Name
  | NoUse !Name
  | Undefined !Name
  | Untouchable !MetaTyVar !Ty
  | ImplicationCheckFail ![MetaTyVar] ![TyConstraint] ![TyConstraint]
  | Escape !MetaTyVar !Ty
  | GeneralizeFail !Ty !Ty ![TyVar]
  | CannotHavePolyTy !PolyTy ![TyVar]
  | LessPolymorphic !PolyTy !PolyTy ![TyVar]
  | CannotUnifyPolyTy !MetaTyVar !PolyTy
  | -- Type classes
    NoInstance !Ty
  | AmbiguousInstances !Ty ![Name]
  | AmbiguousInstGoal !Ty -- metas left in a goal that can no longer be fixed
  | CannotInferInstArg !Ty -- a polymorphic goal of a top-level definition without a signature
  | InstSearchTooDeep !Ty
  | NotInstArgPosition -- {{e}} / {{p}} where the type has an ordinary arrow
  | InstArgUnknownFun -- {{e}} passed to a function of unknown type
  | InstPatNeedsAnnotation
  | NotAClass !Ty
  | InstVarNotInHead !TyVar !Ty -- variable, instance head
  | OutParamVarNotInInputs !TyVar !Ty -- variable, instance head
  | OverlappingInstances !Ty ![Name] -- instance head, instances
  | NotAMethod !Name !Name -- instance, definition
  | MissingMethod !Name !Name -- instance, method
  | -- Kinds
    KindMismatch !Ty !Kind !Kind -- type-level expression, expected kind, actual kind
  | NotAFunctionKind !Ty !Kind
  | UnknownTypeName !Name
  | BadConResult !Name !Name !Ty -- constructor, data type, written result type
  | -- rev* patterns
    RevStarNoEffectR -- the class Base.EffectR is not loaded
  | RevStarNotAlone -- a clause with rev* shares its non-rev part with others
  | -- effect declarations
    EffectNeedsClass !Name -- a class of Base or Base.Internal that is not loaded
  | EffectUsingNotArrow !Ty -- the type of an expression after using
  | EffectUsingTwice !Name -- a class with two instances after using
  | Other !D.Doc

instance Pretty TypeError where
  ppr (TypeError l snippet exprs ctxt doc) =
    -- D.bold (D.text "[TYPE ERROR]") D.<+> D.nest 2
    D.bold (maybe (D.text "<*unknown place*>") ppr l <> text ":" <+> D.red (text "type error"))
      <> line
      <> maybe mempty (<> line <> nest 2 line) snippet
      <> nest
        2
        ( pprDetail doc
            <> pprWhenChecking ctxt
            <> (if null exprs then empty else item (group $ pprContexts (drop (length exprs - 3) exprs)))
        )
    where
      item d = text "-" <+> align d <> line

      pprWhenChecking (CheckingEquality ty1 ty2) =
        D.line
          <> item
            ( D.text "when checking the following types are equivalent:"
                <> D.nest
                  2
                  ( line
                      <> vsep
                        [ hsep [text "Inferred:", align $ ppr ty1]
                        , hsep [text "Expected:", align $ ppr ty2]
                        ]
                  )
            )
      pprWhenChecking (CheckingMoreGeneral ty1 ty2) =
        D.line
          <> item
            ( D.text "when checking the inferred type is more general than the expected."
                <> D.nest
                  2
                  ( line
                      <> vsep
                        [ hsep [text "Inferred:", align $ ppr ty1]
                        , hsep [text "Expected:", align $ ppr ty2]
                        ]
                  )
            )
      pprWhenChecking (CheckingConstraint cs) =
        D.line
          <> item
            ( D.text "when checking constraints:"
                D.<$> D.parens (hsep $ punctuate comma $ map ppr cs)
            )
      pprWhenChecking (CheckingMultiplicities x _mc used provided) =
        D.line
          <> item
            ( D.text "when checking multiplicity of" <+> ppr x
                <> D.nest 2 (line <> vsep [hsep [text "Given:", align $ pprMults provided], hsep [text "Used: ", align $ pprMults used]])
            )
        where
          pprMults [] = text "One"
          pprMults ms = hcat $ punctuate (text "*") (map ppr ms)
      pprWhenChecking (OtherContext d) =
        D.line
          <> item (D.text "when checking" <+> d)
      pprWhenChecking (CheckingType n ty) =
        D.line <> item (D.text "when checking if" <+> ppr n <+> text "has type" <+> ppr ty)
      pprWhenChecking (CheckingSuperclasses n) =
        D.line <> item (D.text "when checking the superclasses of instance" <+> ppr n)
      pprWhenChecking CheckingNone = D.empty

      pprDetail = item . go
        where
          go (UnMatchTy ty1 ty2) =
            D.text "Types do not match:"
              D.<+> D.align (ppr ty1)
              D.<+> D.text "/="
              D.<+> D.align (ppr ty2)
          -- pprDetail (UnMatchTyD ty1 ty2 ty1' ty2') =
          --   D.text "Types do not match" D.<> D.nest 2
          --    ( D.line D.<> D.nest 2 (D.sep [D.text "Expected:", D.align (ppr ty1) ]) D.<>
          --      D.line D.<> D.nest 2 (D.sep [D.text "Inferred:", D.align (ppr ty2) ]) )
          --   D.<$> D.text "More precisely, the following types do not match."
          --   <> D.nest 2 (line <> D.align (ppr ty1') D.<+> D.text "/=" D.<+> D.align (ppr ty2'))

          go (OccurrenceCheck mv ty) =
            D.text "Cannot construct an infinite type:"
              D.<$> D.hsep [ppr mv, D.text "=", D.align (ppr ty)]
          go (MultipleUse v) =
            D.hsep [D.text "Variable", ppr v, D.text "must not be used more than once."]
          go (NoUse v) =
            D.hsep [D.text "Variable", ppr v, D.text "must be used at once."]
          go (Undefined v) =
            D.hsep [D.text "Unbound", ppr v]
          -- TODO: Show what guards the unifnication
          go (Untouchable mv ty) =
            D.vcat
              [ D.text "Cannot unify" <+> ppr mv <+> text "with" <+> ppr ty
              , D.text "because variable" <+> ppr mv <+> text "is untouchable"
              ]
          go (ImplicationCheckFail ex cs cs') =
            D.vcat
              [ D.text "Cannot deduce" <+> ppr cs'
              , D.text "under" <+> ppr cs
              , if null ex then mempty else D.text "with arbitrary choice of " <+> hsep (punctuate comma $ map ppr ex)
              ]
          go (Escape mv ty) =
            D.vcat
              [ text "Cannot unify:" <+> ppr mv <+> text "with" <+> ppr ty
              , text "because skolem variable(s)" <+> hsep (punctuate comma $ map ppr sks) <+> text "escape."
              ]
            where
              sks = [s | s@(SkolemTv _ _ _) <- S.freeTyVars ty]
          go (GeneralizeFail ty1 ty2 _escapedMetaVars) =
            D.hcat
              [ D.text "The inferred type"
              , D.nest 2 (D.line D.<> D.align (ppr ty1))
              , D.line <> D.text "is not polymorphic enough for:"
              , D.nest 2 (D.line D.<> D.align (ppr ty2))
              -- , D.line <> D.text "because variable(s)" <+> hsep (punctuate comma $ map ppr escapedMetaVars) <+> text "are monomorphic."
              ]
          go (LessPolymorphic ty1 ty2 escaped) =
            D.hcat
              [ D.text "Type"
              , D.nest 2 (D.line D.<> D.align (ppr ty1))
              , D.line <> D.text "is less polymorphic than"
              , D.nest 2 (D.line D.<> D.align (ppr ty2))
              , D.line <> D.text "because skolem variable(s)" <+> hsep (punctuate comma $ map ppr escaped) <+> text "escape."
              ]
          go (CannotHavePolyTy polyTy escaped) =
            D.hcat
              [ D.text "the expression cannot have the given type"
              , D.nest 2 (D.line <> D.dquotes (D.align $ ppr polyTy))
              , D.line <> D.text "as skolemized variables(s)" <+> hsep (punctuate comma $ map ppr escaped) <+> text "escape."
              ]
          go (CannotUnifyPolyTy mv polyTy) =
            D.hcat
              [ D.text "Cannot unify polytype"
              , D.nest 2 (D.line <> D.align (ppr polyTy))
              , D.line <> D.text "with an unification variable" <+> ppr mv
              ]
          go (NoInstance ty) =
            D.text "No instance found for" <+> D.align (ppr ty)
          go (AmbiguousInstances ty ns) =
            D.vcat
              [ D.text "Several instances match" <+> D.align (ppr ty) <> D.text ":"
              , D.nest 2 (D.vcat (map ppr ns))
              ]
          go (AmbiguousInstGoal ty) =
            D.vcat
              [ D.text "Ambiguous instance argument:" <+> D.align (ppr ty)
              , D.text "Its type cannot be determined; add a type annotation."
              ]
          go (CannotInferInstArg ty) =
            D.vcat
              [ D.text "Cannot infer the instance argument" <+> D.align (ppr ty)
              , D.text "of a definition without a signature; add a signature."
              ]
          go (InstSearchTooDeep ty) =
            D.text "Instance search for" <+> D.align (ppr ty)
              <+> D.text "is too deep (possibly cyclic instances)."
          go NotInstArgPosition =
            D.text "An instance argument {{...}} is given where an ordinary argument is expected."
          go InstArgUnknownFun =
            D.text "An instance argument {{...}} cannot be passed to a function whose type is unknown; add a type annotation."
          go InstPatNeedsAnnotation =
            D.text "An instance pattern {{...}} needs a type annotation."
          go (NotAClass ty) =
            D.text "Not a class:" <+> D.align (ppr ty)
          go (InstVarNotInHead x hd) =
            D.hsep [D.text "Type variable", ppr x, D.text "does not occur in the instance head", D.align (ppr hd)]
          go (OutParamVarNotInInputs x hd) =
            D.vcat
              [ D.hsep [D.text "Type variable", ppr x, D.text "of an output parameter of the instance head", D.align (ppr hd)]
              , D.text "does not occur in its other arguments, which determine the output parameters."
              ]
          go (OverlappingInstances hd ns) =
            D.nest 2 $
              D.vcat $
                (D.text "Instances for a class with output parameters overlap at" <+> D.align (ppr hd) <> D.text ":")
                  : map ppr ns
          go (KindMismatch t expected actual) =
            D.text "Kinds do not match:"
              <+> D.align (ppr t)
              <> D.nest
                2
                ( D.line
                    <> D.text "has kind"
                    <+> D.align (ppr actual)
                    <> D.comma
                    <> D.line
                    <> D.text "but kind"
                    <+> D.align (ppr expected)
                    <+> D.text "is expected."
                )
          go (NotAFunctionKind t k) =
            D.text "Applied to arguments, but its kind is not of the form k1 -> k2:"
              <+> D.align (ppr t)
              <> D.nest 2 (D.line <> D.text "has kind" <+> D.align (ppr k) <> D.text ".")
          go (UnknownTypeName n) =
            D.text "Not a type constructor, a synonym or a class:" <+> ppr n
          go (BadConResult c tn ty) =
            D.hsep
              [ D.text "The result type of constructor"
              , ppr c
              , D.text "must be an application of"
              , ppr tn <> D.text ":"
              , D.align (ppr ty)
              ]
          go (NotAMethod inst n) =
            D.hsep [ppr n, D.text "is not a method of the class of instance", ppr inst <> D.text "."]
          go (MissingMethod inst m) =
            D.hsep [D.text "Instance", ppr inst, D.text "does not define method", ppr m, D.text "(which has no default)."]
          go RevStarNoEffectR =
            D.text "A rev* pattern needs the class" <+> ppr nameClassEffectR <> D.text ", which is not loaded."
          go (EffectNeedsClass c) =
            D.text "An effect declaration needs the class" <+> ppr c <> D.text ", which is not loaded; import its module."
          go (EffectUsingNotArrow ty) =
            D.vcat
              [ D.text "An expression after using must be an instance of one of the classes"
                  <+> D.hsep (D.punctuate D.comma (map ppr [nameClassInternalArrowR, nameClassInternalInvertibleArrowR, nameClassInternalPinnableArrowR]))
                  <> D.comma
              , D.text "but has type" <+> D.align (ppr ty)
              ]
          go (EffectUsingTwice c) =
            D.text "Two expressions after using are instances of" <+> ppr c <> D.text "."
          go RevStarNotAlone =
            D.vcat
              [ D.text "A clause with rev* patterns must be the only clause with its non-rev part,"
              , D.text "since choosing among such clauses would need a reversible branch."
              ]
          go (Other d) = d

      pprContexts [] = D.empty
      pprContexts [e] = pprContext e
      pprContexts (e : es) = pprContext e D.<$> pprContexts es

      pprContext e =
        D.text "In:"
          D.<+> ppr (location e)
          D.<> D.nest 2 (D.line D.<> ppr e)

-- A typing environment just holds type information.  This reflects
-- our principle; multiplicites are synthesized instead of checked.
type TyEnv = Map Name Ty
type ConEnv = Map Name ConTy

data ClassInfo = ClassInfo
  { ciParams :: ![TyVar]
  , ciOutParams :: ![Int] -- positions of the output parameters
  , ciSupers :: ![Ty]
  , ciMethods :: ![(Name, Ty)]
  , ciDefaults :: ![Name] -- methods with a default implementation
  }

instance Pretty ClassInfo where
  ppr (ClassInfo ps os sups ms ds) =
    D.braces $
      D.align $
        D.vsep
          [ D.text "params:" <+> D.hsep [if i `elem` os then D.parens (D.text "out" <+> ppr p) else ppr p | (i, p) <- zip [0 ..] ps]
          , D.text "supers:" <+> D.hsep (D.punctuate D.comma (map ppr sups))
          , D.text "methods:" <+> D.align (D.vsep [ppr m <+> D.colon <+> ppr t | (m, t) <- ms])
          , D.text "defaults:" <+> D.hsep (map ppr ds)
          ]

type ClassTable = Map Name ClassInfo

-- | The global type of a method: @forall as bs. cs => {{C as}} -> t@.
methodType :: Name -> [TyVar] -> Ty -> Ty
methodType c params sigTy =
  case sigTy of
    TyForAll bs (TyQual cs t) -> TyForAll (params ++ bs) (TyQual cs (TyInstFun dict t))
    t -> TyForAll params (TyQual [] (TyInstFun dict t))
  where
    dict = TyCon c (map TyVar params)

-- | The type @forall as. C as -> Si@ of the projection to the i-th superclass.
superProjType :: Name -> ClassInfo -> Int -> Ty
superProjType c ci i =
  let ps = ciParams ci
  in  TyForAll ps $
        TyQual [] $
          TyFun (TyMult Omega) (TyCon c (map TyVar ps)) (ciSupers ci !! i)

-- | Instances: class name -> instance name -> instance type.
type InstTable = Map Name (Map Name Ty)

mergeInstTable :: InstTable -> InstTable -> InstTable
mergeInstTable = M.unionWith M.union

type TypedClauses = [([S.LPat 'TypeCheck], S.Clause 'TypeCheck)]

data TypedInstance = TypedInstance
  { tiName :: !Name
  , tiType :: !Ty
  , tiClass :: !Name
  , tiLocals :: ![(Name, Ty)] -- its instance arguments as local instances
  , tiSupers :: ![S.LExp 'TypeCheck] -- superclass dictionaries, in terms of tiLocals
  , tiMethods :: ![(Name, PolyTy, TypedClauses)] -- defined methods
  , tiDefaulted :: ![Name] -- omitted methods, filled by their defaults
  }

-- | An instance generated by an effect declaration.
data TypedEffectInstance = TypedEffectInstance
  { teName :: !Name
  , teType :: !Ty
  , teClass :: !Name
  , teLocals :: ![(Name, Ty)] -- the hypotheses as local instances
  , teSupers :: ![Name] -- the instances giving the superclass dictionaries
  , teArrow :: !(S.LExp 'TypeCheck) -- the dictionary of the arrow class
  }

data TypedDefault = TypedDefault
  { tdMethod :: !Name
  , tdClass :: !Name
  , tdType :: !PolyTy -- the global type of the method
  , tdClauses :: !TypedClauses
  }

dummyName :: Name
dummyName = Original (ModuleName "") (User "") (Bare (User ""))

-- A usage environment gathers how many times a variable is used.
--
-- Storing multiplicity variable is necessarly for application for a
-- function of type a # p -> b to an expression that variables used in
-- the expression has multiplicity `p` if it were used one.
type UseMap = Map Name Multiplication

data Multiplication
  = Multiply !Multiplication !Multiplication
  | MSingle !Mul

instance MultiplicityLike Multiplication where
  one = MSingle one
  omega = MSingle omega
  fromMultiplicity = MSingle . fromMultiplicity

instance Lub Multiplication where
  lub (MSingle (MulConst Omega)) _ = MSingle (MulConst Omega)
  lub (MSingle (MulConst One)) t = t
  lub _ (MSingle (MulConst Omega)) = MSingle (MulConst Omega)
  lub t (MSingle (MulConst One)) = t
  lub t1 t2 = Multiply t1 t2

ty2mult :: MultTy -> TC Multiplication
ty2mult = zonkType >=> go
  where
    go (TyMult t) = return $ MSingle (MulConst t)
    go (TyMetaV t) = return $ MSingle (MulVar t)
    go (TyVar t) = pure $ MSingle (MulVarRigid t)
    go t = do
      reportError $ Other $ text "Expected multiplicity, but received" <+> ppr t
      m <- newMetaTyVar multKi
      return $ MSingle (MulVar m)

data Mul = MulConst !Multiplicity | MulVar !MetaTyVar | MulVarRigid !TyVar

instance MultiplicityLike Mul where
  one = MulConst One
  omega = MulConst Omega
  fromMultiplicity = MulConst

m2ty :: Multiplication -> [Ty]
m2ty ms = case go ms [] of
  Nothing -> [omega]
  Just v -> v
  where
    go :: Multiplication -> [Ty] -> Maybe [Ty]
    go (Multiply t1 t2) r = go t1 =<< go t2 r
    go (MSingle m) r =
      case m of
        MulConst Omega -> Nothing
        MulConst One -> return r
        MulVar t -> return (TyMetaV t : r)
        MulVarRigid t -> pure (TyVar t : r)

singletonUseMap :: Name -> UseMap
singletonUseMap n = M.singleton n one

lookupUseMap :: Name -> UseMap -> Maybe Multiplication
lookupUseMap = M.lookup

multiplyUseMap :: UseMap -> UseMap -> UseMap
multiplyUseMap =
  M.merge
    (M.mapMissing $ \_ _ -> MSingle (MulConst Omega))
    (M.mapMissing $ \_ _ -> MSingle (MulConst Omega))
    (M.zipWithMatched $ \_ -> Multiply)

mergeUseMap :: UseMap -> UseMap -> UseMap
mergeUseMap = M.unionWith (\_ _ -> MSingle $ MulConst Omega)

raiseUse :: Multiplication -> UseMap -> UseMap
raiseUse m = fmap (lub m)

emptyUseMap :: UseMap
emptyUseMap = M.empty

deleteUseMap :: Name -> UseMap -> UseMap
deleteUseMap = M.delete

data InferredConstraint
  = ICNormal !TyConstraint
  | ICGuarded
      !(Maybe SrcSpan)
      -- ^ Source location under which this constraint is produced (for error message)
      !WhenChecking
      -- ^ Context under which this constraint is produced (for error message)
      ![MetaTyVar]
      -- ^ Existential type variables
      ![TyConstraint]
      -- ^ Given
      ![InferredConstraint]
      -- ^ Wanted

instance MetaTyVars InferredConstraint where
  metaTyVarsGen f (ICNormal t) = metaTyVarsGen f t
  metaTyVarsGen f (ICGuarded _ _ ex cs ics) = metaTyVarsGen f (ex, cs, ics)

instance Pretty InferredConstraint where
  ppr (ICNormal tc) = ppr tc
  ppr (ICGuarded _ _ ex cs ics) =
    angles (align $ sep [text "Ex" <+> ppr ex, ppr cs, text "==>", ppr ics])

type TypeErrorContext = ([S.LExp 'Renaming], WhenChecking)

data SuspendedCheck = SuspendedCheck {scCheck :: TC ()}

data BenchInfo = BenchInfo
  { biCount :: !Int -- the number of total check happened
  , biTotal :: !Integer -- the total elapsed time (in nano sec)
  }

-- We may want to count some informations depending on keys.
type BMap = M.Map String BenchInfo

pprBi :: BenchInfo -> Doc
pprBi bi =
  let elapsedInNanoSecs :: Double = fromIntegral (biTotal bi) / (10 ** 6)
  in  text "#happened" <+> ppr (biCount bi) <+> text "/" <+> text "elapsed(ms)" <+> text (printf "%2.4f" elapsedInNanoSecs)

pprBMap :: BMap -> Doc
pprBMap bm =
  vcat $ map (\(k, v) -> text "Ev" <+> text k <> text ":" <+> pprBi v) $ M.toList bm

resetBench :: TC ()
resetBench = do
  tc <- ask
  liftIO $ writeIORef (tcBLog tc) M.empty

reportBench :: TC ()
reportBench = do
  tc <- ask
  bm <- liftIO $ readIORef (tcBLog tc)

  liftIO $ putStrLn "-- report --"
  liftIO $ print $ pprBMap bm

-- the following information is used. The information is kept globally.
data TypingContext
  = TypingContext
  { tcRefMvCount :: !(IORef Int)
  , tcRefSvCount :: !(IORef Int)
  , tcTcLevel :: !TcLevel
  , tcIcLevel :: !IcLevel
  , tcConstraint :: !(IORef [InferredConstraint])
  , tcBLog :: !(IORef BMap)
  , tcTyEnv :: !TyEnv -- Current typing environment
  , tcConEnv :: !ConEnv
  , tcSyn :: !SynTable -- Current type synonym table
  , tcClassEnv :: !ClassTable -- classes (own and imported)
  , tcInstEnv :: !InstTable -- global instances (own and imported)
  , tcContexts :: ![S.LExp 'Renaming] -- parent expressions
  , tcLoc :: !(Maybe SrcSpan) -- focused part
  , tcChecking :: !WhenChecking
  , tcDebugLevel :: !Int
  , tcRefErrors :: !(IORef (Seq TypeError))
  , tcDeferredIC :: !(IORef [(TypeErrorContext, SuspendedCheck)])
  -- Type errors are accumulated for better error messages
  , tcExpandLast :: !ExpandLast
  , tcLocalInsts :: ![(Name, Ty)]
  -- Local instances in scope, the innermost first.
  , tcRefGenCount :: !(IORef Int)
  -- Counter for names `Generated i TypeChecking`.
  , tcInstGoals :: !(IORef [InstGoal])
  -- Instance goals not solved yet.
  , tcRevStarHole :: !(Maybe (S.XPREVStar 'TypeCheck))
  -- The EffectR hole of the rev* patterns being checked.
  }

-- | An instance goal.
data InstGoal = InstGoal
  { instGoalId :: !Name
  , instGoalRef :: !(IORef (Maybe (S.LExp 'TypeCheck))) -- the hole in the AST
  , instGoalTy :: !Ty -- the class type
  , instGoalLocals :: ![(Name, Ty)] -- the local instances at creation
  , instGoalLevel :: !TcLevel -- the level at creation
  , instGoalLoc :: !(Maybe SrcSpan)
  , instGoalCtx :: !TypeErrorContext
  }

newGenName :: TC Name
newGenName = do
  cref <- asks tcRefGenCount
  cnt <- liftIO $ atomicModifyIORef' cref $ \cnt -> (cnt + 1, cnt)
  pure $ Generated cnt TypeChecking

withLocalInsts :: [(Name, Ty)] -> TC r -> TC r
withLocalInsts xs = local (\tc -> tc{tcLocalInsts = xs ++ tcLocalInsts tc})

addInstGoals :: [InstGoal] -> TC ()
addInstGoals gs = do
  ref <- asks tcInstGoals
  liftIO $ modifyIORef ref (gs ++)

gatherInstGoals :: TC a -> TC (a, [InstGoal])
gatherInstGoals m = do
  ref <- asks tcInstGoals
  prev <- liftIO $ readIORef ref
  liftIO $ writeIORef ref []
  res <- m
  gs <- liftIO $ readIORef ref
  liftIO $ writeIORef ref prev
  return (res, gs)

-- | Runs a computation in the location and the error context where a goal was made.
atInstGoal :: InstGoal -> TC r -> TC r
atInstGoal g =
  local (\tc -> tc{tcLoc = instGoalLoc g}) . restoreTypeErrorContext (instGoalCtx g)

-- | Whether trailing instance arguments are inserted.
data ExpandLast = ExpandLast | DontExpandLast
  deriving (Eq, Show)

withExpandLast :: ExpandLast -> TC r -> TC r
withExpandLast e = local (\tc -> tc{tcExpandLast = e})

data KeyTC

initTypingContext :: IO TypingContext
initTypingContext = do
  r1 <- newIORef 0
  r2 <- newIORef 0
  r <- newIORef Seq.empty
  rc <- newIORef []
  ric <- newIORef []
  rbm <- newIORef M.empty
  rgen <- newIORef 0
  rgoals <- newIORef []
  return
    TypingContext
      { tcRefMvCount = r1
      , tcRefSvCount = r2
      , tcIcLevel = 0
      , tcTcLevel = 0
      , tcRefErrors = r
      , tcConstraint = rc
      , tcLoc = Nothing
      , tcContexts = []
      , tcChecking = CheckingNone
      , tcDebugLevel = 0
      , tcConEnv = M.empty
      , tcTyEnv = M.empty
      , tcSyn = M.empty
      , tcClassEnv = M.empty
      , tcInstEnv = M.empty
      , tcBLog = rbm
      , tcDeferredIC = ric
      , tcExpandLast = DontExpandLast
      , tcLocalInsts = []
      , tcRefGenCount = rgen
      , tcInstGoals = rgoals
      , tcRevStarHole = Nothing
      }

-- This function must be called before each session of type checking.
refreshTC :: TypingContext -> IO TypingContext
refreshTC tc = do
  r <- newIORef Seq.empty
  rc <- newIORef []
  ric <- newIORef []
  rgoals <- newIORef []
  return $
    tc
      { tcInstGoals = rgoals
      , tcLocalInsts = []
      , tcExpandLast = DontExpandLast
      , tcTyEnv = M.empty
      , tcConEnv = M.empty
      , tcSyn = M.empty
      , tcClassEnv = M.empty
      , tcInstEnv = M.empty
      , tcLoc = Nothing
      , tcConstraint = rc
      , tcRefErrors = r
      , tcChecking = CheckingNone
      , tcContexts = []
      , tcDeferredIC = ric
      }

setEnvs :: TypingContext -> ConEnv -> TypeTable -> SynTable -> ClassTable -> InstTable -> TypingContext
setEnvs tc kenv tenv syn cenv ienv =
  tc
    { tcConEnv = kenv
    , tcTyEnv = tenv
    , tcSyn = syn
    , tcClassEnv = cenv
    , tcInstEnv = ienv
    }

setDebugLevel :: TypingContext -> Int -> TypingContext
setDebugLevel tc lv = tc{tcDebugLevel = lv}

-- | A concrete instance of 'MonadTypeCheck'
--
--   Currently, @ask (key \@KeyDebugLevel)@ always returns @0@.
newtype TC a = TC (ReaderT TypingContext IO a)
  deriving (Functor, MonadReader TypingContext, Applicative, Monad, MonadIO, MonadThrow, MonadCatch)

instance MonadFail TC where
  fail s = do
    liftIO $ putStrLn (prettyCallStack callStack)
    cannotHappen (fromString s)

runSimpleTC :: TypingContext -> TC a -> IO a
runSimpleTC tc (TC m) = runReaderT m tc

instance MonadDebug TC where
  askDebugLevel = asks tcDebugLevel

runTC :: TC a -> TC a
runTC m = do
  res <-
    m
      `catch` ( \(_ :: AbortTyping) -> do
                  return undefined
              )
  tc <- ask
  errs <- liftIO $ readIORef (tcRefErrors tc)
  if not (Seq.null errs)
    then do
      errs' <- mapM zonkTypeError $ toList errs
      staticError $ vcat (map ppr errs')
    else do
      return res

execTC :: TypingContext -> TC a -> IO a
execTC tc m | TC m' <- runTC m = runReaderT m' tc

-- Benchmarking
logBench :: String -> TC a -> TC a
logBench key = logBenchN key 1

logBenchN :: String -> Int -> TC a -> TC a
logBenchN key cnt comp = do
  tc <- ask

  !s <- liftIO $ getTime Monotonic
  !r <- comp
  !e <- liftIO $ getTime Monotonic

  let diff = toNanoSecs (e `diffTimeSpec` s)

  liftIO $ modifyIORef (tcBLog tc) $ M.insertWith mrg key (BenchInfo cnt diff)

  return r
  where
    mrg (BenchInfo i m) (BenchInfo i' m') = BenchInfo (i + i') (m + m')

runTCWith :: CTypeTable -> TypeTable -> SynTable -> ClassTable -> InstTable -> TC a -> TC a
runTCWith ctbl tytbl syntbl clstbl insttbl m = do
  tc <- ask
  tc' <- liftIO $ refreshTC tc
  local (\_ -> setEnvs tc' ctbl tytbl syntbl clstbl insttbl) $ runTC m

execTCWith :: TypingContext -> CTypeTable -> TypeTable -> SynTable -> ClassTable -> InstTable -> TC a -> IO a
execTCWith tc ctbl tytbl syntbl clstbl insttbl m
  | TC m' <- runTCWith ctbl tytbl syntbl clstbl insttbl m = runReaderT m' tc

withClassesAndInstances :: ClassTable -> InstTable -> TC r -> TC r
withClassesAndInstances cls insts =
  local
    ( \tc ->
        tc
          { tcClassEnv = M.union cls (tcClassEnv tc)
          , tcInstEnv = mergeInstTable insts (tcInstEnv tc)
          }
    )

tupleConTy :: Int -> ConTy
tupleConTy n =
  let tvs = [BoundTv (Alpha i (User $ 't' : show i)) typeKi | i <- [1 .. n]]
      tys = map TyVar tvs
  in  -- ConTy tvs [] [] $ foldr (-@) (tupleTy tys) tys
      ConTy tvs [] [] [(t, one) | t <- tys] (tupleTy tys)

--  in TyForAll tvs $ TyQual [] $ foldr (-@) (tupleTy tys) tys

-- | Make a unifiable type varible
arbitraryTy :: TC Ty
arbitraryTy = newMetaTy

abortTyping :: TC a
abortTyping = throwM AbortTyping

-- | Register an error and continue
reportError :: ErrorDetail -> TC ()
reportError mes = do
  tc <- ask
  snippet <- liftIO $ fmap join $ traverse retrieveAndRender (tcLoc tc)
  let err = TypeError (tcLoc tc) snippet (tcContexts tc) (tcChecking tc) mes
  liftIO $ modifyIORef (tcRefErrors tc) $ \s -> s Seq.:|> err

whenChecking :: WhenChecking -> TC a -> TC a
whenChecking t = local (\tc -> tc{tcChecking = t})

whatIsChecking :: TC WhenChecking
whatIsChecking = asks tcChecking

restoreTypeErrorContext :: TypeErrorContext -> TC r -> TC r
restoreTypeErrorContext (exps, wc) = local (\tc -> tc{tcContexts = exps, tcChecking = wc})

currentTypeErrorContext :: TC TypeErrorContext
currentTypeErrorContext = do
  wc <- asks tcChecking
  es <- asks tcContexts
  return (es, wc)

atLoc :: SrcSpan -> TC a -> TC a
atLoc NoLoc = id
atLoc loc = local (\tc -> tc{tcLoc = Just loc})

atExp :: S.LExp 'Renaming -> TC r -> TC r
atExp e = local (\tc -> tc{tcContexts = e : tcContexts tc})

askCurrentTcLevel :: TC TcLevel
askCurrentTcLevel = asks tcTcLevel

readConstraint :: TC [InferredConstraint]
readConstraint = do
  csRef <- asks tcConstraint
  liftIO $ readIORef csRef

addConstraint :: [TyConstraint] -> TC ()
addConstraint cs = do
  csRef <- asks tcConstraint
  liftIO $ modifyIORef csRef (map ICNormal cs ++)

addImpConstraint :: [MetaTyVar] -> [TyConstraint] -> [InferredConstraint] -> TC ()
addImpConstraint ex cs ics = do
  whenC <- asks tcChecking
  srcLoc <- asks tcLoc
  csRef <- asks tcConstraint
  liftIO $ modifyIORef csRef (ICGuarded srcLoc whenC ex cs ics :)

setConstraint :: [InferredConstraint] -> TC ()
setConstraint cs = do
  csRef <- asks tcConstraint
  liftIO $ writeIORef csRef cs

gatherConstraint :: TC a -> TC (a, [InferredConstraint])
gatherConstraint m = do
  csPrev <- readConstraint
  setConstraint []
  res <- m
  cs <- readConstraint
  setConstraint csPrev
  return (res, cs)

askConTypeMaybe :: Name -> TC (Maybe ConTy)
askConTypeMaybe n
  | Just k <- checkNameTuple n =
      return $ Just (tupleConTy k)
  | otherwise = do
      conEnv <- asks tcConEnv
      return (M.lookup n conEnv)

askConType :: SrcSpan -> Name -> TC ConTy
askConType loc n = do
  res <- askConTypeMaybe n
  case res of
    Just cty -> return cty
    Nothing -> do
      atLoc loc (reportError $ Undefined n)
      abortTyping

askType :: SrcSpan -> Name -> TC Ty
askType l n = do
  res <- askConTypeMaybe n
  case res of
    Just cty -> return (conTy2Ty cty)
    Nothing -> do
      tyEnv <- asks tcTyEnv
      case M.lookup n tyEnv of
        Just ty -> do
          ty' <- zonkType ty
          -- debugPrint 4 $ ppr n <+> text ":" <+> ppr ty'
          return ty'
        Nothing -> do
          atLoc l (reportError $ Undefined n)
          arbitraryTy

newMetaTyVar :: Kind -> TC MetaTyVar
newMetaTyVar k = do
  cref <- asks tcRefMvCount
  lv <- asks tcTcLevel
  ilv <- asks tcIcLevel
  cnt <- liftIO $ atomicModifyIORef' cref $ \cnt -> (cnt + 1, cnt)
  ref <- liftIO $ newIORef Nothing
  lref <- liftIO $ newIORef lv
  return $ MetaTyVar cnt ref lref ilv k

readTyVar :: MetaTyVar -> TC (Maybe Ty)
readTyVar mv =
  liftIO $ readIORef (metaRef mv)

writeTyVar :: MetaTyVar -> Ty -> TC ()
writeTyVar mv ty =
  liftIO $ writeIORef (metaRef mv) (Just ty)

newSkolemTyVar :: TyVar -> TC TyVar
newSkolemTyVar ty = do
  cref <- asks tcRefSvCount
  ilv <- asks tcIcLevel
  cnt <- liftIO $ atomicModifyIORef' cref $ \cnt -> (cnt + 1, cnt)
  return $ SkolemTv ty cnt ilv

-- | Used to implement bidirectional type checking.
-- @Check t@ means that a term's type is checked against @t@.
-- @Infer alpha@ means that a term's type is inferred to be unified with @alpha@.
data Expected t = Check t | Infer (TCRef Ty)

newtype TCRef a = TCRef (IORef a)

newTCRef :: a -> TC (TCRef a)
newTCRef = fmap TCRef . liftIO . newIORef

readTCRef :: TCRef a -> TC a
readTCRef (TCRef ref) = liftIO (readIORef ref)

writeTCRef :: TCRef a -> a -> TC ()
writeTCRef (TCRef ref) v = liftIO $ writeIORef ref v

defer :: SuspendedCheck -> TC ()
defer sc = do
  ref <- asks tcDeferredIC
  tec <- currentTypeErrorContext
  liftIO $ modifyIORef ref ((tec, sc) :)

resolveSyn :: Ty -> TC Ty
resolveSyn ty = do
  synMap <- asks tcSyn
  go synMap ty
  where
    goQ synMap (TyQual cs t) =
      TyQual <$> mapM (goC synMap) cs <*> go synMap t

    -- goC synMap (MEqMax t1 t2 t3) =
    --   MEqMax <$> go synMap t1 <*> go synMap t2 <*> go synMap t3

    goC synMap (MSub ts1 ts2) =
      MSub <$> go synMap ts1 <*> traverse (go synMap) ts2
    goC synMap (TyEq t1 t2) =
      TyEq <$> go synMap t1 <*> go synMap t2

    go _synMap (TyVar x) = return (TyVar x)
    go synMap (TyForAll ns t) =
      TyForAll ns <$> goQ synMap t
    go _synMap (TyMetaV m) = return (TyMetaV m)
    go synMap (TySyn origTy actualTy) =
      TySyn origTy <$> go synMap actualTy
    go synMap orig@(TyConst c) = goSpine synMap orig c []
    go synMap orig@(TyApp _ _) =
      case splitTyApp orig of
        (TyConst c, ts) -> goSpine synMap orig c ts
        (h, ts) -> foldl TyApp <$> go synMap h <*> mapM (go synMap) ts
    go synMap (TyFun m t1 t2) = TyFun <$> go synMap m <*> go synMap t1 <*> go synMap t2
    go synMap (TyInstFun c t) = TyInstFun <$> go synMap c <*> go synMap t
    go _ (TyMult m) = return $ TyMult m

    goSpine synMap orig c ts =
      case M.lookup c synMap of
        Nothing ->
          TyCon c <$> mapM (go synMap) ts
        Just (ns, tyBody)
          | length ns <= length ts ->
              let (as, rest) = splitAt (length ns) ts
              in  TySyn orig <$> go synMap (foldl TyApp (substTy (zip ns as) tyBody) rest)
        -- unreachable: ty2ty rejects partial applications
        Just _ -> do
          reportError $ Other $ D.hsep [D.text "Type synonym", D.dquotes (ppr c), D.text "must be fully-applied."]
          abortTyping

-- withVar x ty mult =
--   local (\tc -> tc { tcTyEnv = M.insert x (ty, mult) (tcTyEnv tc) })

currentLevel :: TC TcLevel
currentLevel = asks tcTcLevel

pushLevel :: TC a -> TC a
pushLevel m = do
  -- perform computation.
  res <- local (\tc -> tc{tcTcLevel = succ (tcTcLevel tc)}) m

  tref <- asks tcDeferredIC
  -- deferred
  deferred <- liftIO $ readIORef tref

  debugPrint 4 $ red $ text "#deferred checks:" <+> ppr (length deferred)

  procDeferred deferred

  return res
  where
    procDeferred [] = return ()
    procDeferred ((tyc, q) : qs) = do
      restoreTypeErrorContext tyc $ scCheck q
      procDeferred qs

currentIcLevel :: TC IcLevel
currentIcLevel = asks tcIcLevel

pushIcLevel :: TC a -> TC a
pushIcLevel = localIcLevel succ

localIcLevel :: (IcLevel -> IcLevel) -> TC a -> TC a
localIcLevel f = local $ \tc -> tc{tcIcLevel = f (tcIcLevel tc)}

withVar :: Name -> Ty -> TC a -> TC a
withVar x ty = local (\tc -> tc{tcTyEnv = M.insert x ty (tcTyEnv tc)})

withSyn :: Name -> ([TyVar], Ty) -> TC r -> TC r
withSyn tv v = local (\tc -> tc{tcSyn = M.insert tv v (tcSyn tc)})

withCon :: Name -> ConTy -> TC a -> TC a
withCon c ty = local (\tc -> tc{tcConEnv = M.insert c ty (tcConEnv tc)})

-- | A new meta of kind @Type@.
newMetaTy :: TC Ty
newMetaTy = newMetaTyWithKind typeKi

newMetaMult :: TC Ty
newMetaMult = newMetaTyWithKind multKi

newMetaTyWithKind :: Kind -> TC Ty
newMetaTyWithKind k = TyMetaV <$> newMetaTyVar k

newMetaKind :: TC Kind
newMetaKind = newMetaTyWithKind sortKi

withVars :: [(Name, Ty)] -> TC r -> TC r
withVars ns m = foldr (uncurry withVar) m ns

withCons :: [(Name, ConTy)] -> TC r -> TC r
withCons ns m = foldr (uncurry withCon) m ns

withSyns :: [(Name, ([TyVar], Ty))] -> TC r -> TC r
withSyns xs m = foldr (uncurry withSyn) m xs

zonkMetaTyVar :: MetaTyVar -> TC Ty
zonkMetaTyVar mv = {- trace "zonk!" $ -} do
  res <- readTyVar mv
  case res of
    Nothing -> return (TyMetaV mv)
    Just ty -> do
      ty' <- zonkType ty
      writeTyVar mv ty'
      return ty'

zonkType :: Ty -> TC Ty
zonkType (TyVar n) = return $ TyVar n
zonkType (TyConst c) = return (TyConst c)
zonkType (TyApp t1 t2) = TyApp <$> zonkType t1 <*> zonkType t2
zonkType (TyFun m t1 t2) = TyFun <$> zonkType m <*> zonkType t1 <*> zonkType t2
zonkType (TyInstFun c t) = TyInstFun <$> zonkType c <*> zonkType t
zonkType (TyForAll ns t) =
  TyForAll ns <$> zonkTypeQ t
zonkType (TyMetaV m) = zonkMetaTyVar m
zonkType (TySyn origTy ty) =
  TySyn <$> zonkType origTy <*> zonkType ty
zonkType (TyMult m) = return (TyMult m)

zonkTypeQ :: QualTy -> TC QualTy
zonkTypeQ (TyQual cs t) = TyQual <$> traverse zonkTypeC cs <*> zonkType t

zonkTypeC :: TyConstraint -> TC TyConstraint
zonkTypeC (MSub t1 ts2) = MSub <$> zonkType t1 <*> traverse zonkType ts2
zonkTypeC (TyEq t1 t2) = TyEq <$> zonkType t1 <*> zonkType t2

zonkTypeIC :: InferredConstraint -> TC InferredConstraint
zonkTypeIC (ICNormal c) = ICNormal <$> zonkTypeC c
zonkTypeIC (ICGuarded loc wc ex cs ics) = ICGuarded loc wc ex <$> mapM zonkTypeC cs <*> mapM zonkTypeIC ics

zonkTypeError :: TypeError -> TC TypeError
zonkTypeError (TypeError loc snippet es wc res) = do
  wc' <- zonkWhenChecking wc
  res' <- zonkErrorDetail res
  return $ TypeError loc snippet es wc' res'

zonkWhenChecking :: WhenChecking -> TC WhenChecking
zonkWhenChecking (CheckingEquality t1 t2) =
  CheckingEquality <$> zonkType t1 <*> zonkType t2
zonkWhenChecking (CheckingMoreGeneral t1 t2) =
  CheckingMoreGeneral <$> zonkType t1 <*> zonkType t2
zonkWhenChecking (CheckingConstraint cs) =
  CheckingConstraint <$> traverse zonkTypeC cs
zonkWhenChecking (CheckingMultiplicities x mc ts1 ts2) =
  CheckingMultiplicities x mc <$> mapM zonkType ts1 <*> mapM zonkType ts2
zonkWhenChecking (CheckingType n ty) =
  CheckingType n <$> zonkType ty
zonkWhenChecking (CheckingSuperclasses n) = return (CheckingSuperclasses n)
zonkWhenChecking (OtherContext d) = return (OtherContext d)
zonkWhenChecking CheckingNone = return CheckingNone

zonkErrorDetail :: ErrorDetail -> TC ErrorDetail
zonkErrorDetail (UnMatchTy t1 t2) = UnMatchTy <$> zonkType t1 <*> zonkType t2
zonkErrorDetail (OccurrenceCheck tv ty) =
  OccurrenceCheck tv <$> zonkType ty
zonkErrorDetail (ImplicationCheckFail ex cs cs') = do
  ex' <- filterM (\mv -> do res <- readTyVar mv; pure $ isNothing res) ex
  ImplicationCheckFail ex' <$> mapM zonkTypeC cs <*> mapM zonkTypeC cs'
zonkErrorDetail (Untouchable m t) =
  Untouchable <$> pure m <*> zonkType t
zonkErrorDetail (GeneralizeFail ty1 ty2 tyvs) =
  GeneralizeFail <$> zonkType ty1 <*> zonkType ty2 <*> pure tyvs
zonkErrorDetail (LessPolymorphic ty1@(TyMetaV mv) ty2 escaped) = do
  ty2' <- zonkType ty2
  if containsForAll ty2'
    then
      pure $ CannotUnifyPolyTy mv ty2'
    else
      LessPolymorphic <$> zonkType ty1 <*> pure ty2' <*> pure escaped
  where
    containsForAll (TyForAll _ _) = True
    containsForAll (TyApp t1 t2) = containsForAll t1 || containsForAll t2
    containsForAll (TyFun m t1 t2) = any containsForAll [m, t1, t2]
    containsForAll (TyInstFun c t) = containsForAll c || containsForAll t
    containsForAll (TySyn _ t) = containsForAll t
    containsForAll (TyConst _) = False
    containsForAll (TyVar _) = False
    containsForAll (TyMetaV _) = False
    containsForAll (TyMult _) = False
zonkErrorDetail (LessPolymorphic ty1 ty2 escaped) =
  LessPolymorphic <$> zonkType ty1 <*> zonkType ty2 <*> pure escaped
zonkErrorDetail (NoInstance ty) = NoInstance <$> zonkType ty
zonkErrorDetail (AmbiguousInstances ty ns) = AmbiguousInstances <$> zonkType ty <*> pure ns
zonkErrorDetail (AmbiguousInstGoal ty) = AmbiguousInstGoal <$> zonkType ty
zonkErrorDetail (CannotInferInstArg ty) = CannotInferInstArg <$> zonkType ty
zonkErrorDetail (InstSearchTooDeep ty) = InstSearchTooDeep <$> zonkType ty
zonkErrorDetail (NotAClass ty) = NotAClass <$> zonkType ty
zonkErrorDetail (KindMismatch t k1 k2) = KindMismatch <$> zonkType t <*> zonkType k1 <*> zonkType k2
zonkErrorDetail (NotAFunctionKind t k) = NotAFunctionKind <$> zonkType t <*> zonkType k
zonkErrorDetail res = pure res

skolemize :: PolyTy -> TC ([TyVar], QualTy)
skolemize (TyForAll tvs ty) = do
  sks1 <- localIcLevel (const (-1)) $ mapM newSkolemTyVar tvs
  (sks2, TyQual cs2 ty2) <- skolemizeQ $ substTyQ (zip tvs $ map TyVar sks1) ty
  return (sks1 ++ sks2, TyQual cs2 ty2)
skolemize (TyFun m argTy resTy) = do
  (sks, TyQual cs resTy') <- skolemize resTy
  pure (sks, TyQual cs (TyFun m argTy resTy'))
skolemize ty = return ([], TyQual [] ty)

skolemizeQ :: QualTy -> TC ([TyVar], QualTy)
skolemizeQ (TyQual cs ty) = do
  (sks, TyQual cs' ty') <- skolemize ty
  pure (sks, TyQual (cs ++ cs') ty')

unify :: MonoTy -> MonoTy -> TC ()
unify ty1 ty2 = do
  ty1' <- resolveSyn ty1
  ty2' <- resolveSyn ty2
  -- Check: is it ok that ty1' and ty2' are not zonked?
  unifyWork ty1' ty2'

unifyWork :: MonoTy -> MonoTy -> TC ()
unifyWork (TySyn _ t1) t2 = unifyWork t1 t2
unifyWork t1 (TySyn _ t2) = unifyWork t1 t2
unifyWork (TyMetaV mv1) (TyMetaV mv2) | mv1 == mv2 = return ()
unifyWork (TyMetaV mv) ty = unifyMetaTyVar mv ty
unifyWork ty (TyMetaV mv) = unifyMetaTyVar mv ty
unifyWork (TyConst c) (TyConst c') | c == c' = return ()
unifyWork (TyApp t1 t2) (TyApp t1' t2') = do
  unifyWork t1 t1'
  unifyWork t2 t2'
unifyWork (TyFun m t1 t2) (TyFun m' t1' t2') = do
  unifyWork m m'
  unifyWork t1 t1'
  unifyWork t2 t2'
unifyWork (TyInstFun c t) (TyInstFun c' t') = do
  unifyWork c c'
  unifyWork t t'
unifyWork (TyMult m) (TyMult m') | m == m' = return ()
unifyWork (TyVar x1) (TyVar x2) | x1 == x2 = return ()
unifyWork (TyVar x) t = do
  ok <- checkBindKind (tyVarKind x) t
  when ok $ do
    icLevel <- currentIcLevel
    when (icLevel == 0) $ reportError $ UnMatchTy (TyVar x) t
    addConstraint [TyEq (TyVar x) t]
unifyWork t (TyVar x) = do
  ok <- checkBindKind (tyVarKind x) t
  when ok $ do
    icLevel <- currentIcLevel
    when (icLevel == 0) $ reportError $ UnMatchTy (TyVar x) t
    addConstraint [TyEq t (TyVar x)]
unifyWork pty1@(TyForAll tvs1 _) (TyForAll tvs2 qty2)
  | length tvs1 == length tvs2 = do
      (skVars, TyQual cs1 ty1) <- skolemize pty1
      let TyQual cs2 ty2 = substTyQ (zip tvs2 $ map TyVar skVars) qty2

      addImpConstraint [] cs1 (map ICNormal cs2)
      addImpConstraint [] cs2 (map ICNormal cs1)

      unifyWork ty1 ty2
unifyWork ty1 ty2 = do
  ty1' <- zonkType ty1
  ty2' <- zonkType ty2
  reportError $ UnMatchTy ty1' ty2'

unifyMetaTyVar :: MetaTyVar -> MonoTy -> TC ()
unifyMetaTyVar mv ty2 = do
  res <- readTyVar mv
  case res of
    Just ty -> unify ty ty2
    Nothing ->
      unifyUnboundMetaTyVar mv ty2

-- Inspired from GHC's implementation.
shouldBeSwapped :: MetaTyVar -> MetaTyVar -> TC Bool
shouldBeSwapped mv1 mv2 = do
  lv1 <- readTcLevelMv mv1
  lv2 <- readTcLevelMv mv2
  return $
    if
      | metaIcLevel mv1 < metaIcLevel mv2 ->
          -- NB: mv1 := mv2 is possible a's IC-level is equivalent or greater to the current.
          -- Thus, this swapping increases chance for the substitution to succeed.
          True
      | lv1 < lv2 ->
          -- No technical reason, but we prioritise outer level variables to survive.
          True
      | otherwise ->
          False

unifyUnboundMetaTyVar :: MetaTyVar -> MonoTy -> TC ()
unifyUnboundMetaTyVar mv (TyMetaV mv2) = do
  res <- readTyVar mv2
  sw <- shouldBeSwapped mv mv2
  cIcLevel <- asks tcIcLevel
  case res of
    Nothing ->
      if
        | mv == mv2 -> return ()
        | otherwise -> do
            ok <- checkBindKind (metaKind mv) (TyMetaV mv2)
            when ok $
              if sw
                then substituteUnif cIcLevel mv2 (TyMetaV mv)
                else substituteUnif cIcLevel mv (TyMetaV mv2)
    Just ty2' -> unifyUnboundMetaTyVar mv ty2'
unifyUnboundMetaTyVar mv ty2 = do
  ty2' <- zonkType ty2
  let mvs = metaTyVars [ty2']
  cIcLevel <- asks tcIcLevel
  if mv `elem` mvs
    then do
      reportError $ OccurrenceCheck mv ty2'
      -- We abort typing when occurrence check fails; otherwise, zonkType can diverge.
      abortTyping
    else do
      ok <- checkBindKind (metaKind mv) ty2'
      when ok $ substituteUnif cIcLevel mv ty2'

-- | Checks that a variable of kind @k@ may be bound to @ty@.
checkBindKind :: Kind -> Ty -> TC Bool
checkBindKind k ty
  | k == sortKi = pure True
  | otherwise = do
      k' <- askKindOf ty
      if k == k'
        then pure True
        else do
          reportError $ KindMismatch ty k k'
          pure False

askKindOf :: Ty -> TC Kind
askKindOf ty = do
  tbl <- asks tcTyEnv
  pure $ kindOf tbl ty

-- | Unifies two kinds; the caller reports the failure.
unifyKind :: Kind -> Kind -> TC Bool
unifyKind k1 k2 = do
  k1' <- zonkType k1
  k2' <- zonkType k2
  case (k1', k2') of
    (TyMetaV m1, TyMetaV m2) | m1 == m2 -> pure True
    (TyMetaV m, k) -> bind m k
    (k, TyMetaV m) -> bind m k
    (TyConst a, TyConst b) -> pure (a == b)
    (TyApp a1 a2, TyApp b1 b2) -> do
      ok <- unifyKind a1 b1
      if ok then unifyKind a2 b2 else pure False
    _ -> pure False
  where
    bind m k
      | m `elem` metaTyVars k = pure False
      | otherwise = writeTyVar m k >> pure True

-- Assumption: ty is already zonked.
substituteUnif :: IcLevel -> MetaTyVar -> MonoTy -> TC ()
-- TODO: Implement escape checking (substituting variables more than the current IC level should be disabled
substituteUnif cIcLevel mv ty
  | metaIcLevel mv < cIcLevel =
      -- keep the constraint to hope that it will be resolved by `given` constraints
      addConstraint [TyEq (TyMetaV mv) ty]
  -- reportError $ Untouchable mv ty
  | metaIcLevel mv <= skIcLevel ty =
      reportError $ Escape mv ty
  | otherwise = do
      debugPrint 4 $ red $ brackets (ppr cIcLevel) <> text "unifying" <+> ppr mv <+> text "with" <+> ppr ty
      lvl <- readTcLevelMv mv
      ty'Adjusted <- capLevel lvl ty
      writeTyVar mv ty'Adjusted

{-# INLINE minimum' #-}
{-# SPECIALIZE INLINE minimum' :: [TcLevel] -> TcLevel #-}
minimum' :: (Ord a, Bounded a) => [a] -> a
minimum' = foldl' min maxBound

newtype MM f a = MM {runMM :: f a}

instance (Applicative f, Monoid a) => Semigroup (MM f a) where
  MM m1 <> MM m2 = MM $ (<>) <$> m1 <*> m2

instance (Applicative f, Monoid a) => Monoid (MM f a) where
  mempty = MM $ pure mempty

tcLevel :: (MetaTyVars t) => t -> TC TcLevel
tcLevel t =
  getMin <$> (runMM $ metaTyVarsGen (\mv -> MM $ Min <$> liftIO (readTcLevelMv mv)) t)

skIcLevel :: (S.FreeTyVars t TyVar) => t -> IcLevel
skIcLevel =
  getMax
    . S.foldMapVars
      ( \x -> case x of
          SkolemTv _ _ lv -> Max lv
          _ -> mempty
      )
      (\_ m -> m)
