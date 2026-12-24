module Main where

import           Language.Sparcl.REPL  (VerbosityLevel, startREPL)
import           System.Console.GetOpt
import           System.Environment

import           Data.Maybe            (fromMaybe)
import           Paths_sparcl          (getDataDir)
import           Text.Read             (readMaybe)

data OptConf = OptConf { optSearchPath     :: !(Maybe [FilePath]),
                         optStdlibDir      :: !(Maybe FilePath),
                         optInputFile      :: !(Maybe FilePath),
                         optVerbosityLevel :: !VerbosityLevel,
                         optHelpMode       :: !Bool }

initOptConf :: OptConf
initOptConf = OptConf { optSearchPath = Nothing,
                        optStdlibDir = Nothing,
                        optInputFile  = Nothing,
                        optVerbosityLevel = 0,
                        optHelpMode = False }

options :: [ OptDescr (OptConf -> OptConf) ]
options =
  [ Option ['v'] ["verbosity"] (OptArg optV "VERBOSITY") "Set the verbosity level to VERBOSITY.",
    Option []    ["stdlib"]    (ReqArg optS "DIR") "Use the standard modules in DIR.",
    Option ['h'] ["help"]      (NoArg optH) "Show this help message."
  ]
  where
    optV m c = c { optVerbosityLevel = fromMaybe 1 (readMaybe =<< m) }
    optS d c = c { optStdlibDir = Just d }
    optH c = c { optHelpMode = True }

helpMessage :: IO ()
helpMessage = do
  prog <- getProgName
  let header =
        unlines [ "An interactive environment for Sparcl.",
                  "Usage: " ++ prog ++ " OPTIONS [FILENAME]" ]
  putStrLn (usageInfo header options)



parseArgs :: IO (Maybe OptConf)
parseArgs = do
  args <- getArgs
  case getOpt Permute options args of
    (os, rest, []) ->
      return $ Just $ foldr (.) id os (makeInit rest)
    (_, _, errs) -> do
      putStrLn (concat errs)
      helpMessage
      return Nothing
  where
    makeInit (f:_) = initOptConf { optInputFile = Just f }
    makeInit _     = initOptConf


main :: IO ()
main = do
  res <- parseArgs
  case res of
    Just oc ->
      if optHelpMode oc then
        helpMessage
      else do
        stdlib <- maybe getDataDir return (optStdlibDir oc)
        startREPL (optVerbosityLevel oc) stdlib (optSearchPath oc) (optInputFile oc)
    Nothing -> return ()
