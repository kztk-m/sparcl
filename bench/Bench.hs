import Control.Exception (evaluate)
import Control.Monad.IO.Class
import Control.Monad.Reader

import Text.Printf

import Language.Sparcl.Exception
import Language.Sparcl.Module (
  ModuleContext (..),
  ModuleInfo (..),
  loadModule,
  runLoader,
 )
import Language.Sparcl.Name (baseModule)
import Language.Sparcl.Pretty hiding ((<$>))
import Language.Sparcl.Renaming
import Language.Sparcl.Surface.Parsing
import Language.Sparcl.Surface.Syntax (Module (..))
import Language.Sparcl.Typing.TCMonad
import Language.Sparcl.Typing.Typing
import Language.Sparcl.Value (Value)

import Control.Monad (replicateM)
import qualified System.Clock as Clock

{-# SPECIALIZE bench :: String -> Int -> TC a -> TC a #-}
bench :: forall m a. (MonadIO m) => String -> Int -> m a -> m a
bench str trials m = do
  !s <- liftIO $ Clock.getTime Clock.Monotonic
  !res <- replicateM trials (withTime m)
  !e <- liftIO $ Clock.getTime Clock.Monotonic

  let diff :: Double = fromIntegral (Clock.toNanoSecs (Clock.diffTimeSpec e s)) / (10 ** 6) -- in seconcs
  liftIO $ putStrLn $ printf "Elapsed (%s): %2.4f ms" str (diff / fromIntegral trials)

  let ts = map snd res
  let tt = sum ts
  let mean :: Double = fromInteger tt / fromIntegral trials / (10 ** 6) -- in seconds
  let var :: Double = fromInteger (sum [(a * fromIntegral trials - tt) ^ (2 :: Integer) | a <- ts]) / (fromIntegral trials ** 3) / (10 ** 12)

  liftIO $ putStrLn $ printf "mean: %2.4f ms / var: %2.4f ms^2" mean var

  return (last $ map fst res)
  where
    withTime :: m a -> m (a, Integer)
    withTime comp = do
      s <- liftIO $ Clock.getTime Clock.Monotonic
      !r <- comp
      e <- liftIO $ Clock.getTime Clock.Monotonic

      let diff = Clock.toNanoSecs (Clock.diffTimeSpec e s)
      return (r, diff)

runM :: TC a -> IO a
runM (TC m) = do
  tc <- initTypingContext
  runReaderT m tc

checkType :: ModuleContext Value -> FilePath -> Int -> IO ()
checkType baseContext fp trials = runM $ do
  s <- liftIO $ readFile fp
  Module currentModule _exports _imports decls <- either (staticError . text) return $ parseModule fp s

  -- For simplificity, we ignore imports here

  let nameTable = mcNameTable baseContext
  let opTable = mcOpTable baseContext

  let nameError (l, d) = staticError (nest 2 (ppr l </> d))

  (renamedDecls, tyDecls, synDecls, classDecls, instDecls, effectDecls, _newNames, _newOpTable, (extValues, _extTypes)) <-
    liftIO $ either nameError return $ runRenaming nameTable opTable $ renameTopDecls currentModule decls

  let tyEnv = mcTypeTable baseContext
  let conEnv = mcConTable baseContext
  let synEnv = mcSynTable baseContext
  let classEnv = mcClassTable baseContext
  let instEnv = mcInstTable baseContext

  let comp = do
        (_typedDecls, nts, _dataDecls', _typeDecls', _newCTypeTable, _newSynTable, _newClassTable, _newInstTable, _typedDefaults, _typedInsts, _typedEffectInsts) <-
          runTCWith conEnv tyEnv synEnv classEnv instEnv $ inferTopDecls renamedDecls tyDecls synDecls classDecls instDecls effectDecls extValues
        liftIO $ evaluate nts

  _ <- comp
  resetBench

  liftIO $ putStrLn $ take 80 (cycle "-")

  nts' <- bench ("Typing (" ++ fp ++ ")") trials comp

  -- forM_ nts' $ \(n, t) -> do
  --   liftIO $ print $ ppr n <+> text ":" <+> ppr t
  reportBench
  liftIO $ putStrLn $ "Processed: " ++ show (length nts') ++ " definitions."

  liftIO $ putStrLn $ take 80 (cycle "-")
  liftIO $ putStrLn ""

  return ()

main :: IO ()
main = do
  tc <- initTypingContext
  base <- runLoader "./sparcl_stdlib" ["."] 0 tc (loadModule baseModule (\_ _ -> pure []))
  let baseContext = miModuleContext base
  checkType baseContext "./Examples/F.sparcl" 1000
  checkType baseContext "./Examples/GV_func.sparcl" 1000
  checkType baseContext "./Examples/App1.sparcl" 10000
  checkType baseContext "./Examples/App10.sparcl" 10000
