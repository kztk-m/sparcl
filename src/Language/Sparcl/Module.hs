{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE DerivingStrategies #-}
{-# LANGUAGE TypeApplications #-}

module Language.Sparcl.Module (
  ModuleContext (..),
  ModuleInfo (..),
  Loader (..),
  runLoader,
  runLoaderWith,
  readModule,
  loadModule,
  primitiveValues,
  typeOfExpressionStr,
  valueOfExpressionStr,
) where

import qualified Data.Map as M
import qualified Data.Set as S

import Data.Function (on)
import Data.Ratio ((%))

import System.Directory as Dir (canonicalizePath, doesFileExist)
import qualified System.FilePath as FP ((<.>), (</>))

import Control.Monad (filterM, forM, forM_, unless, when)
import Control.Monad.IO.Class

import Language.Sparcl.Pretty hiding ((<$>))

import Language.Sparcl.Core.Syntax
import Language.Sparcl.Desugar
import Language.Sparcl.EffectImpl (effectHooks)
import Language.Sparcl.Exception
import Language.Sparcl.MemoryImpl (memoryTypes, memoryValues)
import Language.Sparcl.Renaming
import qualified Language.Sparcl.Surface.Syntax as Surf
import Language.Sparcl.Typing.TCMonad
import Language.Sparcl.Typing.Type
import Language.Sparcl.Typing.Typing
import Language.Sparcl.Value

import Control.DeepSeq (NFData (..))
import Control.Exception (evaluate)
import Control.Monad.Reader (MonadReader (local), ReaderT (..), asks)
import Data.IORef (IORef, modifyIORef', newIORef, readIORef)
import Language.Sparcl.DebugPrint
import Language.Sparcl.Pass (Pass (..))
import Language.Sparcl.Surface.Parsing

data ModuleInfo v = ModuleInfo
  { miModuleName :: !ModuleName
  , miModuleContext :: ModuleContext v
  }

data ModuleContext v = ModuleContext
  { mcNameTable :: !NameTable
  , mcOpTable :: !OpTable
  , mcTypeTable :: !TypeTable
  , mcConTable :: !CTypeTable
  , mcSynTable :: !SynTable
  , mcValueTable :: !(M.Map Name v)
  , mcClassTable :: !ClassTable
  , mcInstTable :: !InstTable
  }

instance Semigroup (ModuleContext v) where
  m1 <> m2 =
    ModuleContext
      { mcNameTable = M.unionWith S.union (mcNameTable m1) (mcNameTable m2)
      , mcOpTable = M.union (mcOpTable m1) (mcOpTable m2)
      , mcTypeTable = M.union (mcTypeTable m1) (mcTypeTable m2)
      , mcConTable = M.union (mcConTable m1) (mcConTable m2)
      , mcSynTable = M.union (mcSynTable m1) (mcSynTable m2)
      , mcValueTable = M.union (mcValueTable m1) (mcValueTable m2)
      , mcClassTable = M.union (mcClassTable m1) (mcClassTable m2)
      , mcInstTable = mergeInstTable (mcInstTable m1) (mcInstTable m2)
      }

emptyModuleContext :: ModuleContext v
emptyModuleContext = ModuleContext{mcNameTable = M.empty, mcOpTable = M.empty, mcTypeTable = M.empty, mcConTable = M.empty, mcSynTable = M.empty, mcValueTable = M.empty, mcClassTable = M.empty, mcInstTable = M.empty}

instance Monoid (ModuleContext v) where
  mempty = emptyModuleContext

-- for caching.
type ModuleTable v = M.Map ModuleName (ModuleInfo v)

data LoadContext v = LoadContext
  { lcStdlibDir :: !FilePath -- directory of the standard modules
  , lcSearchPath :: ![FilePath]
  , lcDebugLevel :: !Int
  , lcTC :: !TypingContext
  , lcModuleContext :: !(ModuleContext v)
  , lcModuleTable :: !(IORef (ModuleTable v))
  , lcPrimitives :: !(M.Map Name v) -- implementations of external values
  }

-- type M v m a = (MonadModule v m) => St.StateT (ModuleTable v) m a
newtype Loader v a = Loader (ReaderT (LoadContext v) IO a)
  deriving newtype (Functor, Applicative, Monad, MonadIO, MonadReader (LoadContext v))

getModuleTable :: Loader v (ModuleTable v)
getModuleTable = do
  ref <- asks lcModuleTable
  liftIO $ readIORef ref

updateModuleTable :: (ModuleTable v -> ModuleTable v) -> Loader v ()
updateModuleTable upd = do
  ref <- asks lcModuleTable
  liftIO $ modifyIORef' ref upd
instance MonadDebug (Loader v) where
  askDebugLevel = asks lcDebugLevel

-- | Runs a loader, starting from no module.
runLoader :: FilePath -> [FilePath] -> Int -> TypingContext -> Loader Value a -> IO a
runLoader stdlib sp dl tc = runLoaderWith stdlib sp dl tc primitiveValues mempty

runLoaderWith :: FilePath -> [FilePath] -> Int -> TypingContext -> M.Map Name v -> ModuleContext v -> Loader v a -> IO a
runLoaderWith stdlib sp dl tc prims mc (Loader m) = do
  r <- newIORef M.empty
  runReaderT m (LoadContext{lcStdlibDir = stdlib, lcSearchPath = sp, lcDebugLevel = dl, lcTC = tc, lcModuleContext = mc, lcModuleTable = r, lcPrimitives = prims})

-- | The values implemented by the processor.
primitiveValues :: M.Map Name Value
primitiveValues = M.unions [externalValues, effectHooks, memoryValues]

-- | Implementations of the external values of the standard modules.
externalValues :: M.Map Name Value
externalValues =
  M.fromList
    [ base "+" |-> intOp (+)
    , base "-" |-> intOp (-)
    , base "*" |-> intOp (*)
    , base "%" |-> (VFun $ \(VLit (LitInt n)) -> return $ VFun $ \(VLit (LitInt m)) -> return $ VLit (LitRational (fromIntegral n % fromIntegral m)))
    , base "+%" |-> ratOp (+)
    , base "-%" |-> ratOp (-)
    , base "*%" |-> ratOp (*)
    , base "/%" |-> ratOp (/)
    , base "eqInt" |-> (VFun $ \n -> return $ VFun $ \m -> return $ fromBool $ ((==) `on` unInt) n m)
    , base "leInt" |-> (VFun $ \n -> return $ VFun $ \m -> return $ fromBool $ ((<=) `on` unInt) n m)
    , base "ltInt" |-> (VFun $ \n -> return $ VFun $ \m -> return $ fromBool $ ((<) `on` unInt) n m)
    , base "eqChar" |-> (VFun $ \c -> return $ VFun $ \d -> return $ fromBool $ ((==) `on` unChar) c d)
    , base "leChar" |-> (VFun $ \c -> return $ VFun $ \d -> return $ fromBool $ ((<=) `on` unChar) c d)
    , base "ltChar" |-> (VFun $ \c -> return $ VFun $ \d -> return $ fromBool $ ((<) `on` unChar) c d)
    , base "eqRational" |-> (VFun $ \n -> return $ VFun $ \m -> return $ fromBool $ ((==) `on` unRat) n m)
    , base "leRational" |-> (VFun $ \n -> return $ VFun $ \m -> return $ fromBool $ ((<=) `on` unRat) n m)
    , base "ltRational" |-> (VFun $ \n -> return $ VFun $ \m -> return $ fromBool $ ((<) `on` unRat) n m)
    ]
  where
    unInt (VLit (LitInt n)) = n
    unInt _ = cannotHappen $ text "Not an integer"
    unChar (VLit (LitChar n)) = n
    unChar _ = cannotHappen $ text "Not a character"
    unRat (VLit (LitRational n)) = n
    unRat _ = cannotHappen $ text "Not a rational"

    fromBool True = VCon conTrue []
    fromBool False = VCon conFalse []

    intOp f = VFun $ \(VLit (LitInt n)) -> return $ VFun $ \(VLit (LitInt m)) -> return (VLit (LitInt (f n m)))
    ratOp f = VFun $ \(VLit (LitRational n)) -> return $ VFun $ \(VLit (LitRational m)) -> return (VLit (LitRational (f n m)))

    base n = nameInBase (User n)
    a |-> b = (a, b)
    infix 0 |->

-- | The external types of the standard modules.
primitiveTypes :: S.Set Name
primitiveTypes = S.union (S.fromList [nameTyInt, nameTyChar, nameTyRational]) memoryTypes

withImport :: ModuleInfo v -> Loader v r -> Loader v r
withImport mo = local $ \lc ->
  let mc = lcModuleContext lc
  in  lc{lcModuleContext = miModuleContext mo <> mc}

withImports :: [ModuleInfo v] -> Loader v r -> Loader v r
withImports ms comp =
  foldr withImport comp ms

ext :: String
ext = "sparcl"

moduleNameToFilePath :: ModuleName -> FilePath
moduleNameToFilePath (ModuleName mo) = go mo
  where
    go = go2' id

    go2' ds [] = ds "" FP.<.> ext
    go2' ds (c : cs)
      | c == '.' = ds "" FP.</> go2' id cs
      | otherwise = go2' (ds . (c :)) cs

--  (foldr1 (FP.</>) mn) FP.<.> ext

restrictNames :: [Name] -> ModuleInfo v -> ModuleInfo v
restrictNames ns mi =
  mi
    { miModuleContext =
        ModuleContext
          { mcNameTable = M.mapMaybe conv (mcNameTable mc)
          , mcOpTable = restrict (mcOpTable mc)
          , mcTypeTable = M.filterWithKey (\n _ -> S.member n (S.union ns' reachableTyNames) || isImplicitValueName (mcClassTable mc) (mcInstTable mc) n) (mcTypeTable mc)
          , mcConTable = restrict (mcConTable mc)
          , mcSynTable = restrict (mcSynTable mc)
          , mcValueTable = M.filterWithKey (\n _ -> S.member n ns' || isImplicitValueName (mcClassTable mc) (mcInstTable mc) n) (mcValueTable mc)
          , mcClassTable = mcClassTable mc
          , mcInstTable = mcInstTable mc
          }
    }
  where
    mc = miModuleContext mi
    ns' = S.fromList ns

    restrict :: M.Map Name a -> M.Map Name a
    restrict x = M.restrictKeys x ns'

    reachableTyNames = closeSyns (S.unions (map tyConNames roots)) S.empty
      where
        roots =
          M.elems (restrict (mcTypeTable mc))
            ++ map conTy2Ty (M.elems (restrict (mcConTable mc)))
            ++ map snd (M.elems (restrict (mcSynTable mc)))
            ++ concat [ciSupers ci ++ map snd (ciMethods ci) | ci <- M.elems (mcClassTable mc)]
            ++ concatMap M.elems (M.elems (mcInstTable mc))
    closeSyns todo done
      | S.null todo = done
      | otherwise =
          let done' = S.union done todo
              new = S.unions [tyConNames body | n <- S.toList todo, Just (_, body) <- [M.lookup n (mcSynTable mc)]]
          in  closeSyns (new `S.difference` done') done'

    mnsI = S.fromList [(mn, n) | Original mn n _ <- ns]

    conv mns =
      let res = S.intersection mns mnsI
      in  if S.null res
            then
              Nothing
            else
              Just res

-- | Values referred to by generated code: instances, superclass projections, default methods and class methods.
isImplicitValueName :: ClassTable -> InstTable -> Name -> Bool
isImplicitValueName classes insts n =
  isSuperProjName n
    || isDefaultName n
    || any (M.member n) (M.elems insts)
    || any (any ((== n) . fst) . ciMethods) (M.elems classes)

-- | Finds the file of a module, in the standard library directory first.
searchModule :: ModuleName -> Loader v FilePath
searchModule mo = do
  stdlib <- asks lcStdlibDir
  dirs <- asks lcSearchPath
  let file = moduleNameToFilePath mo
  let stdFile = stdlib FP.</> file
  let searchFiles = [dir FP.</> file | dir <- dirs]
  isStd <- liftIO $ Dir.doesFileExist stdFile
  found <- liftIO $ filterM Dir.doesFileExist searchFiles
  if isStd
    then do
      stdPath <- liftIO $ Dir.canonicalizePath stdFile
      others <- liftIO $ filterM (fmap (/= stdPath) . Dir.canonicalizePath) found
      case others of
        [] -> return stdFile
        fp : _ ->
          staticError $
            text "The standard module" <+> ppr mo <+> text "is also found on the search path:" <+> ppr fp
    else case found of
      fp : _ -> return fp
      [] -> do
        vlevel <- askDebugLevel
        staticError $ text "Cannot find module:" <+> ppr mo <> reportSearchFiles vlevel (stdFile : searchFiles)
  where
    reportSearchFiles vlevel sf
      | vlevel < 2 = mempty
      | otherwise =
          line <> text "Files searched:" <+> align (vcat (map ppr sf))

importNames :: ModuleName -> [Loc SurfaceName] -> ModuleInfo v -> Loader v (ModuleInfo v)
importNames mn ns m = do
  onames <- forM ns $ \(Loc loc n) ->
    case n of
      Bare bn -> return (Original mn bn (Bare bn))
      _ ->
        staticError $
          nest 2 $
            vcat
              [ ppr loc
              , text "Qualified names in the import list:" <+> ppr n
              ]

  return $ restrictNames onames m

exportNames :: [Loc SurfaceName] -> ModuleInfo v -> Loader v (ModuleInfo v)
exportNames ns m = do
  -- In general, ns can contain names that come from other modules.
  -- Then, exporting is done by filtering all the available names.

  nameTbl <- M.union (mcNameTable $ miModuleContext m) <$> asks (mcNameTable . lcModuleContext)
  opTbl <- M.union (mcOpTable $ miModuleContext m) <$> asks (mcOpTable . lcModuleContext)
  typeTbl <- M.union (mcTypeTable $ miModuleContext m) <$> asks (mcTypeTable . lcModuleContext)
  conTbl <- M.union (mcConTable $ miModuleContext m) <$> asks (mcConTable . lcModuleContext)
  synTbl <- M.union (mcSynTable $ miModuleContext m) <$> asks (mcSynTable . lcModuleContext)
  valTbl <- M.union (mcValueTable $ miModuleContext m) <$> asks (mcValueTable . lcModuleContext)

  onames <- forM ns $ \(Loc loc n) ->
    case S.toList <$> M.lookup n nameTbl of
      Just [(mn, bn)] -> return (Original mn bn n)
      Just qs ->
        staticError $
          nest 2 $
            vcat
              [ ppr loc
              , text "Ambiguous name in the export list:" <+> ppr n
              , text "candidates are:"
              , vcat (map ppr qs)
              ]
      Nothing ->
        staticError $
          nest 2 $
            vcat
              [ ppr loc
              , text "Unbound name in the export list:" <+> ppr n
              ]

  return $
    restrictNames onames $
      m
        { miModuleContext =
            ModuleContext
              { mcNameTable = nameTbl
              , mcOpTable = opTbl
              , mcTypeTable = typeTbl
              , mcConTable = conTbl
              , mcSynTable = synTbl
              , mcValueTable = valTbl
              , mcClassTable = mcClassTable (miModuleContext m)
              , mcInstTable = mcInstTable (miModuleContext m)
              }
        }

-- readModule :: FilePath -> M v m ModuleInfo
-- readModule fp = do
--   -- Clear cache.
--   modifyModuleTable (const $ M.empty)
--   -- reset emvironments.
--   localDefinedNames (const []) $
--     localOpTable (const $ M.empty) $
--       localTypeTable (const $ M.empty) $
--         localSynTable (const $ M.empty) $
--           withImport baseModuleInfo $
--             readModuleWork fp

askTC :: Loader v TypingContext
askTC = do
  tc <- asks lcTC
  dl <- askDebugLevel
  pure (tc{tcDebugLevel = dl})

readExp :: String -> Loader v (Loader v (Exp Name), Ty)
readExp str = do
  nameTable <- asks (mcNameTable . lcModuleContext)
  opTable <- asks (mcOpTable . lcModuleContext)

  debugPrint 1 $ text "Parsing expression..."
  parsedExp <- either (staticError . text) return $ parseExp' "<*repl*>" str
  debugPrint 1 $ text "Parsing Ok."
  debugPrint 1 $ text "Renaming expression..."
  (renamedExp, _) <- either nameError return $ runRenaming nameTable opTable (renameExp 0 M.empty parsedExp)
  debugPrint 1 $ text "Renaming Ok."

  typeTable <- asks (mcTypeTable . lcModuleContext)
  conTable <- asks (mcConTable . lcModuleContext)
  synTable <- asks (mcSynTable . lcModuleContext)
  classTable <- asks (mcClassTable . lcModuleContext)
  instTable <- asks (mcInstTable . lcModuleContext)

  debugPrint 1 $ text "Type checking expression..."
  debugPrint 3 $
    text "under:"
      <+> align
        ( vcat
            [ text "tyenv: " <+> align (pprMap typeTable)
            , text "synenv:" <+> align (pprMap synTable)
            ]
        )

  -- liftIO $ setEnvs tinfo typeTable synTable
  (typedExp, ty) <- do
    tc <- askTC
    liftIO $ execTCWith tc conTable typeTable synTable classTable instTable $ inferExp renamedExp
  debugPrint 1 $ text "Type checking Ok."
  ty' <- liftIO $ evaluate ty

  let eComp = do
        debugPrint 1 $ text "Desugaring expression..."
        desugaredExp <- do
          tc <- askTC
          liftIO $ execTC tc $ withClassesAndInstances classTable M.empty $ runDesugar $ desugarExp typedExp
        debugPrint 1 $ text "Desugaring Ok."
        debugPrint 2 $ nest 2 $ vsep [text "Desugared:", align (ppr desugaredExp)]

        liftIO $ evaluate desugaredExp

  return (eComp, ty')

typeOfExpressionStr :: String -> Loader v Ty
typeOfExpressionStr s = do
  (_, ty) <- readExp s
  pure ty

valueOfExpressionStr :: String -> (M.Map Name v -> Bind Name -> IO [(Name, v)]) -> Loader v v
valueOfExpressionStr s interp = do
  (mExp, ty) <- readExp s
  e <- mExp

  valEnv <- asks (mcValueTable . lcModuleContext)
  let name = Generated (-1) REPL
  res <- liftIO $ interp valEnv [(name, ty, e)]
  case res of
    [(_, v)] -> pure v
    _ -> rtError $ text "internal error in evaluation"

interpDecls ::
  (NFData v) =>
  Maybe ModuleName
  -> Surf.Decls 'Parsing (Loc (Surf.TopDecl 'Parsing))
  -> (M.Map Name v -> Bind Name -> IO [(Name, v)])
  -> Loader v (ModuleInfo v)
interpDecls mCurrentModuleName decls interp = do
  let currentModule
        | Just n <- mCurrentModuleName = n
        | otherwise = ModuleName "<nowhere>"

  nameTable <- asks (mcNameTable . lcModuleContext)
  opTable <- asks (mcOpTable . lcModuleContext)

  debugPrint 1 $ text "Renaming ..."
  debugPrint 2 $
    group $
      text "w.r.t."
        </> vcat
          [ nest 2 (text "opTable:" <> line <> align (pprMap opTable))
          , nest 2 (text "nameMap:" <> line <> align (pprMap (M.map S.toList nameTable)))
          ]

  -- (decls', newDefinedNames, newOpTable, newDataTable, newSynTable) <-
  --        liftIO $ runDesugar mod definedNames opTable (desugarTopDecls decls)

  (renamedDecls, tyDecls, synDecls, classDecls, instDecls, effectDecls, newNames, newOpTable, (extValues, extTypes)) <-
    liftIO $ either nameError return $ runRenaming nameTable opTable $ renameTopDecls currentModule decls

  extValueEnv <- checkExternals currentModule extValues extTypes

  -- debugPrint $ "Desugaring Ok."
  -- debugPrint $ show (D.group $ D.nest 2 $ D.text "Desugared syntax:" D.</> D.align (ppr decls'))

  -- debugPrint $ "Type checking ..."
  -- debugPrint $ show (D.text "under ty env" D.<+> pprMap tyEnv)

  debugPrint 1 $ text "Renaming Ok."
  debugPrint 2 $ ppr renamedDecls

  tyEnv <- asks (mcTypeTable . lcModuleContext)
  conEnv <- asks (mcConTable . lcModuleContext)
  synEnv <- asks (mcSynTable . lcModuleContext)
  classEnv <- asks (mcClassTable . lcModuleContext)
  instEnv <- asks (mcInstTable . lcModuleContext)

  debugPrint 1 $ text "Type checking ..."
  debugPrint 2 $ text "under ty env" </> pprMap tyEnv

  (typedDecls, nts, _dataDecls', _typeDecls', newCTypeTable, newSynTable, newClassTable, newInstTable, typedDefaults, typedInsts, typedEffectInsts) <- do
    tc <- askTC
    liftIO $
      execTCWith tc conEnv tyEnv synEnv classEnv instEnv $
        inferTopDecls renamedDecls tyDecls synDecls classDecls instDecls effectDecls extValues

  debugPrint 1 $ text "Type checking Ok."
  debugPrint 1 $ text "Desugaring ..."
  let allClasses = M.union newClassTable classEnv
  bind <- do
    tc <- askTC
    liftIO $
      execTC tc $
        withClassesAndInstances allClasses M.empty $
          runDesugar $
            desugarTopDecls newClassTable allClasses typedDefaults typedInsts typedEffectInsts typedDecls

  debugPrint 1 $ text "Desugaring Ok."
  debugPrint 2 $ text "Desugared:" <> line <> align (vcat (map (\(x, _, e) -> ppr (x, e)) bind))

  -- loadPath <- ask (key @KeyLoadPath)
  -- let hsFile = loadPath FP.</> targetFilePath currentModule

  -- liftIO $ do let dir = FP.takeDirectory hsFile
  --             Dir.createDirectoryIfMissing True dir
  --             writeFile hsFile $
  --               show $ toDocTop currentModule exports imports dataDecls' typeDecls' bind

  -- for de

  valEnv <- asks (mcValueTable . lcModuleContext)
  hooks <- asks (M.filterWithKey (\n _ -> isEffectHookName n) . lcPrimitives)
  newValueEnv <- (extValueEnv ++) <$> liftIO (interp (M.unions [M.fromList extValueEnv, hooks, valEnv]) bind)
  let !() = rnf $ map snd newValueEnv

  let newNameTable =
        let mns = [(mn, n) | Original mn n _ <- S.toList newNames]
        in  M.fromList $
              [(Bare n, S.singleton (mn, n)) | (mn, n) <- mns]
                ++ [(Qual mn n, S.singleton (mn, n)) | (mn, n) <- mns]

  let newMod =
        ModuleInfo
          { miModuleName = currentModule
          , miModuleContext =
              ModuleContext
                { mcOpTable = newOpTable
                , mcNameTable = newNameTable
                , mcSynTable = newSynTable
                , mcTypeTable = M.fromList nts
                , mcConTable = newCTypeTable
                , mcValueTable = M.union (M.fromList newValueEnv) (M.filterWithKey (\n _ -> isImplicitValueName classEnv instEnv n) valEnv)
                , mcClassTable = allClasses
                , mcInstTable = mergeInstTable newInstTable instEnv
                }
          }
  pure newMod

-- | Matches the external declarations of a module with the processor's tables.
checkExternals :: ModuleName -> [Loc (Name, a)] -> [Loc Name] -> Loader v [(Name, v)]
checkExternals mo extValues extTypes = do
  prims <- asks lcPrimitives
  vs <- forM extValues $ \(Loc loc (n, _)) ->
    case M.lookup n prims of
      Just v -> pure (n, v)
      Nothing -> staticError $ nest 2 $ vcat [ppr loc, text "No built-in implementation of the external value:" <+> ppr n]
  forM_ extTypes $ \(Loc loc n) ->
    unless (S.member n primitiveTypes) $
      staticError $ nest 2 $ vcat [ppr loc, text "No built-in external type:" <+> ppr n]
  let declared = S.fromList (map (fst . unLoc) extValues ++ map unLoc extTypes)
      missing = [n | n <- M.keys prims ++ S.toList primitiveTypes, isUser n, moduleOf n == Just mo, not (S.member n declared)]
  unless (null missing) $
    staticError $ nest 2 $ vcat [text "Module" <+> ppr mo <+> text "must declare as external:", vcat (map ppr missing)]
  pure vs
  where
    moduleOf (Original m _ _) = Just m
    moduleOf _ = Nothing

    isUser (Original _ (User _) _) = True
    isUser _ = False

nameError :: (Pretty t) => (t, Doc) -> a
nameError (l, d) = staticError (nest 2 (ppr l </> d))

readModule :: (NFData v) => FilePath -> (M.Map Name v -> Bind Name -> IO [(Name, v)]) -> Loader v (ModuleInfo v)
readModule fp interp = do
  debugPrint 1 $ text "Parsing" <+> ppr fp <+> text "..."
  s <- liftIO $ readFile fp
  Module currentModule exports imports decls <- either (staticError . text) return $ parseModule fp s

  debugPrint 1 $ text "Parsing Ok."
  debugPrint 2 $ ppr decls

  -- Base is imported implicitly, unless imported explicitly.
  let imports'
        | currentModule == baseModule || any ((== baseModule) . importModuleName) imports = imports
        | otherwise = Import baseModule Nothing : imports

  ms <- forM imports' $ \(Import m is) -> do
    md <- loadModule m interp
    case is of
      Nothing -> return md
      Just ns ->
        importNames m ns md -- restrictNames (map (qualifyName m) ns) md) imports
  withImports ms $ do
    newMod <- interpDecls (Just currentModule) decls interp
    newMod' <- case exports of
      Just es -> exportNames es newMod
      Nothing -> return newMod

    updateModuleTable (M.insert currentModule newMod')
    return newMod'

-- | Loads a module by name, unless it is loaded already.
loadModule :: (NFData v) => ModuleName -> (M.Map Name v -> Bind Name -> IO [(Name, v)]) -> Loader v (ModuleInfo v)
loadModule mo interp = do
  modTable <- getModuleTable
  case M.lookup mo modTable of
    Just modData -> return modData
    Nothing -> do
      fp <- searchModule mo
      m <- readModule fp interp
      when (miModuleName m /= mo) $
        staticError $
          text "The file" <+> ppr fp <+> text "must define module" <+> ppr mo
      return m
