module Language.Sparcl.Value where

import Language.Sparcl.Pretty as D

import Control.DeepSeq
import qualified Data.Map as M

import Control.Monad.Reader

import Language.Sparcl.Exception
import Language.Sparcl.Literal
import Language.Sparcl.Name

import Control.Monad (zipWithM)
import Control.Monad.Fail
import Control.Monad.Fix (MonadFix (..))
import System.IO.Unsafe (unsafeInterleaveIO)

data Value
  = VCon !Name ![Value]
  | VLit !Literal
  | VFun !(Value -> Eval Value)
  | VRes !(Resources -> Eval Value) !(Value -> Eval Resources)
  | VResources !Resources

newtype Eval a = MkEval (ReaderT Int IO a) deriving (Functor, Applicative, Monad, MonadReader Int, MonadFix, MonadIO)

eqCheck :: Value -> Value -> Maybe Bool
eqCheck (VLit l1) (VLit l2) = Just (l1 == l2)
eqCheck (VCon n1 vs1) (VCon n2 vs2) = fmap (((n1 == n2 && length vs1 == length vs2) &&) . and) (zipWithM eqCheck vs1 vs2)
eqCheck _ _ = Nothing

instance Show Value where
  show = prettyShow

runEval :: Eval a -> IO a
runEval = runEvalAt 0

runEvalAt :: Int -> Eval a -> IO a
runEvalAt lvl (MkEval a) = runReaderT a lvl

-- | Runs a computation when its result is demanded, as for recursive bindings.
lazily :: Eval a -> Eval a
lazily m = do
  lvl <- ask
  liftIO $ unsafeInterleaveIO $ runEvalAt lvl m

instance MonadFail Eval where
  fail = cannotHappen . D.text

type ValueTable = M.Map Name Value
type Env = M.Map Name Value

instance NFData Value where
  -- NB: dictionaries may be cyclic, so their fields are forced only to WHNF.
  rnf (VCon c vs) | isDictName c = foldr seq () vs
  rnf (VCon c vs) = rnf (c, vs)
  rnf (VLit l) = rnf l
  rnf (VFun _) = ()
  rnf (VRes _ _) = ()
  rnf (VResources h) = rnf h

instance Pretty Value where
  pprPrec _ (VCon c vs)
    | Just _ <- checkNameTuple c =
        D.tupled (map (pprPrec 0) vs)
  pprPrec _ (VCon c vs)
    | Just _ <- checkNameWTuple c =
        text "&" <> D.tupled (map (pprPrec 0) vs)
  pprPrec _ (VCon c _) | isDictName c = ppr c
  pprPrec _ (VCon c []) = ppr c
  pprPrec k (VCon c vs) =
    parensIf (k > 9) $
      ppr c D.<+> D.hsep [pprPrec 10 v | v <- vs]
  pprPrec _ (VLit l) = ppr l
  pprPrec _ (VFun _) = D.text "<function>"
  pprPrec _ (VRes _ _) = D.text "<reversible computation>"
  pprPrec _ (VResources h) = pprResources h

-- type Eval = ReaderT Int (Either String)

extendsEnv :: [(Name, Value)] -> Env -> Env
extendsEnv nvs env = foldr (uncurry extendEnv) env nvs

lookupEnv :: Name -> Env -> Eval Value
lookupEnv n env = case M.lookup n env of
  Nothing ->
    rtError $
      D.text "Undefined variable:"
        D.<+> ppr n
        D.</> D.text "Searched through: "
        D.<+> ppr (M.keys env)
  -- -- if nothing, we treat the variable were reversible one.
  -- return $ VRes (lookupEnvR n) (return . singletonEnv n)
  Just v -> return v

singletonEnv :: Name -> Value -> Env
singletonEnv = M.singleton

extendEnv :: Name -> Value -> Env -> Env
extendEnv = M.insert

unionEnv :: Env -> Env -> Env
unionEnv = M.union

emptyEnv :: Env
emptyEnv = M.empty

pprEnv :: Env -> Doc
pprEnv env =
  D.sep
    [ ppr k D.<+> D.text "=" D.<+> ppr v
    | (k, v) <- M.toList env
    ]

evalTest :: Eval a -> IO a
evalTest = runEval

-- case runReaderT a 0 of
--   Left  s -> Fail.fail s
--   Right v -> return v

type Addr = Int
type Resources = M.Map Addr Value

pprResources :: Resources -> Doc
pprResources heap =
  D.encloseSep (D.text "{") (D.text "}") (D.comma D.<> D.space) $
    [ ppr k D.<+> D.text "=" D.<+> ppr v
    | (k, v) <- M.toList heap
    ]

newAddr :: (Addr -> Eval a) -> Eval a
newAddr f = do
  i <- ask
  local (+ 1) $ f i

newAddrs :: Int -> ([Addr] -> Eval a) -> Eval a
newAddrs n f = do
  i <- ask
  local (+ n) $ f [i .. i + n - 1]

lookupResources :: Addr -> Resources -> Eval Value
lookupResources n heap = case M.lookup n heap of
  Nothing -> rtError $ D.text "Undefined addr" D.<+> D.ppr n D.<+> D.text "in" D.<+> pprResources heap
  Just v -> return v

extendResources :: Addr -> Value -> Resources -> Resources
extendResources = M.insert

unionResources :: Resources -> Resources -> Resources
unionResources = M.union

emptyResources :: Resources
emptyResources = M.empty

removeResources :: Addr -> Resources -> Resources
removeResources = M.delete

removesResources :: [Addr] -> Resources -> Resources
removesResources xs heap = foldl (flip removeResources) heap xs

singletonResources :: Addr -> Value -> Resources
singletonResources = M.singleton
