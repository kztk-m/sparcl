{-# LANGUAGE CPP #-}

module Language.Sparcl.Surface.Parser.Exp where

import Language.Sparcl.Literal
import Language.Sparcl.Multiplicity
import Language.Sparcl.Name
import Language.Sparcl.Pass
import Language.Sparcl.SrcLoc
import Language.Sparcl.Surface.Syntax hiding (whereClause)

import qualified Text.Megaparsec as P
import qualified Text.Megaparsec.Char as P
import qualified Text.Megaparsec.Char.Lexer as L

import Language.Sparcl.Surface.Parser.Helper
import Language.Sparcl.Surface.Parser.Id

import Text.Megaparsec ((<|>))

import Control.Monad

import Data.List (foldl', nub, (\\))
import Data.Maybe (fromMaybe)

-- import Language.Sparcl.Pretty (ppr)

import Control.Arrow (left)
import qualified Data.Char

full :: P m a -> P m a
full p = sp *> p <* P.eof

#if MIN_VERSION_megaparsec(9,0,0)
pprError :: (P.Stream s, P.VisualStream s, P.TraversableStream s, P.ShowErrorComponent e) => P.ParseErrorBundle s e -> String
pprError = P.errorBundlePretty
#elif MIN_VERSION_megaparsec(7,0,0)
pprError :: (P.Stream s, P.ShowErrorComponent e) => P.ParseErrorBundle s e -> String
pprError = P.errorBundlePretty
#else
pprError :: (Ord t, P.ShowToken t, P.ShowErrorComponent e) => P.ParseError t e -> String
pprError = P.parseErrorPretty
#endif

parseExp :: String -> Either String (LExp 'Parsing)
parseExp = left pprError . P.runParser (full expr) "<unknown source>"

parseExp' :: FilePath -> String -> Either String (LExp 'Parsing)
parseExp' fp = left pprError . P.runParser (full expr) fp

parseModule :: FilePath -> String -> Either String (Module 'Parsing)
parseModule fp = left pprError . P.runParser (full modul) fp

parseDecl :: String -> Either String (Decls 'Parsing (Loc (TopDecl 'Parsing)))
parseDecl = left pprError . P.runParser (full topDecls) "<unknown source>"

-- -- -- ptest :: P IO a -> String -> IO (Either (P.ParseError Char Void) a)
-- -- ptest :: (Monad m, Show (P.Token s), Show e) => ParsecT e s m b -> s -> m b
-- ptest p s = do
--   res <- P.runParserT p "<unknown source>" s
--   case res of
--     Left err -> error (P.parseErrorPretty err)
--     Right r  -> return r

{-
E ::= \ P1 ... Pn -> E
   |  let localDecs in E
   |  case E of alts end
   |  OpExp

-}
expr :: (Monad m) => P m (LExp 'Parsing)
expr =
  ( do
      e <- opExpr
      m <- P.optional (symbol ":" *> typeExpr)
      case m of
        Just ty -> pure $ Loc (location e <> location ty) $ Sig e ty
        Nothing -> pure e
  )

assignment :: (Monad m) => P m (LPat 'Parsing, LExp 'Parsing)
assignment = do
  p <- pat
  void leftArrow
  e <- expr
  return (p, e)

simplePat :: (Monad m) => P m (LPat 'Parsing)
simplePat =
  loc $
    conPat
      <|> varPat
      <|> (unLoc <$> tuplePat)
      -- No wTuplePat, as it doesn't work well with the current inference.
      <|> wildPat
      <|> instPat
  where
    instPat =
      PInst <$> instBraces pat

    conPat = do
      c <- L.lexeme sp qconName
      return $ PCon c []

    varPat =
      PVar <$> L.lexeme sp varName

    wildPat = do
      void $ symbol "_"
      return (PWild () :: Pat 'Parsing)

tuplePat :: (Monad m) => P m (LPat 'Parsing)
tuplePat =
  mkTuplePat
    <$> parens (pat `P.sepBy` comma)

-- wTuplePat :: (Monad m) => P m (LPat 'Parsing)
-- wTuplePat =
--   mkWTuplePat
--     <$> P.between (symbol "&(") (symbol ")") (pat `P.sepBy` comma)

pat :: (Monad m) => P m (LPat 'Parsing)
pat = do
  s <- getSrcLoc
  -- rev* first: keyword "rev" also accepts the prefix of "rev*".
  m <- P.optional ((PREVStar () <$ revStar) <|> (PREV <$ keyword "rev"))
  p <- appPat
  case m of
    Just f -> return $ Loc (s <> location p) $ f p
    Nothing -> return p

appPat :: (Monad m) => P m (LPat 'Parsing)
appPat =
  P.try
    ( loc $ do
        c <- qconName
        sp
        ps <- P.some simplePat
        return $ PCon c ps
    )
    <|> simplePat

introForAll :: LTy 'Parsing -> LTy 'Parsing
introForAll = introForAllExcept []

-- | Same as 'introForAll', but leaves the given type variables free.
introForAllExcept :: [SurfaceName] -> LTy 'Parsing -> LTy 'Parsing
introForAllExcept xs ty =
  let freeVars = filter (`notElem` xs) $ freeTyVars ty
  in  foldr (\x -> Loc (location ty) . TForall (TyBinder x Nothing)) ty freeVars

-- where
--   list _ []     = id
--   list f (x:xs) = f x . list f xs

--   goL xs = go xs . unLoc

--   goC xs (MSub   t1 t2)    = list (goL xs) t1 . list (goL xs) t2
--   goC xs (MEq    t1 t2)

--   go xs (TVar x) | x `Set.member` xs = id
--                  | otherwise         = Set.insert x
--   go xs (TForall x t) = goL (Set.insert x xs) t
--   go xs (TQual cs t)  = list (goC xs) cs . goL xs t

--   go xs (TCon _ ts) = list (goL xs) ts
--   go _  (TMult _)   = id

typeExpr :: (Monad m) => P m (LTy 'Parsing)
typeExpr = do
  ef <- P.optional forallBinders
  mid <- getSrcLoc
  ctxt <- P.optional $ P.try (constraint <* dRightArrow)
  ty <- arrTy
  return $ maybe id mkForalls ef $ maybe id (\cs -> Loc (mid <> location ty) . TQual cs) ctxt ty

-- | @forall b1 ... bn .@
forallBinders :: (Monad m) => P m [TyBinder 'Parsing]
forallBinders = symForAll *> P.many tyBinder <* symbol "."

mkForalls :: [TyBinder 'Parsing] -> LTy 'Parsing -> LTy 'Parsing
mkForalls bs r = foldr (\b -> Loc (location r) . TForall b) r bs

-- | @x@ or @(x : k)@.
tyBinder :: (Monad m) => P m (TyBinder 'Parsing)
tyBinder =
  (\x -> TyBinder x Nothing) <$> L.lexeme sp varName
    <|> parens (TyBinder <$> L.lexeme sp varName <* symbol ":" <*> (Just <$> kindExpr))

-- | @Type@, @Multiplicity@, or @k1 -> k2@.
kindExpr :: (Monad m) => P m (LTy 'Parsing)
kindExpr = do
  k1 <- kindAtom
  m <- P.optional (rightArrow *> kindExpr)
  return $ maybe k1 (\k2 -> mkTApps (Loc (location k1 <> location k2) (TCon (BuiltIn nameKiArr))) [k1, k2]) m
  where
    kindAtom =
      kindName "Type" nameKindType
        <|> kindName "Multiplicity" nameKindMultiplicity
        <|> parens kindExpr

    kindName s n = do
      start <- getSrcLoc
      void $ P.try (P.string s <* P.notFollowedBy P.alphaNumChar)
      end <- getSrcLoc
      sp
      return $ Loc (start <> end) $ TCon (BuiltIn n)

constraint :: (Monad m) => P m [TConstraint 'Parsing]
constraint =
  singleConstraint
    <|> parens (concat <$> constraint `P.sepBy` comma)

singleConstraint :: (Monad m) => P m [TConstraint 'Parsing]
singleConstraint = do
  ms1 <- multiplicities
  leConstraint ms1 <|> eqConstraint ms1
  where
    leConstraint ms1 = do
      void symbolTyLE
      ms2 <- multiplicities
      return [MSub ms1 ms2]
    eqConstraint ms1 = do
      void symbolTyEq
      ms2 <- multiplicities
      return [MSub ms1 ms2, MSub ms2 ms1]

    multiplicities =
      multiplicity `P.sepBy` symbolMult

    -- m1 <- multiplicity
    -- maxConstraint m1 <|> subConstraint m1
    --   where
    --     maxConstraint m1 = do
    --       void symbolTyEq
    --       m2 <- multiplicity
    --       void symbolMult
    --       m3 <- multiplicity
    --       return [MEqMax m1 m2 m3]

    --     subConstraint m1 = do
    --       void symbolTyLE
    --       m2 <- multiplicity
    --       return [MSub m1 m2]

    -- TODO: move them to Helper.hs with appropriate naming.
    symbolTyLE = symbol "<=" <|> symbol "≦"
    symbolTyEq = symbol "~" <|> symbol "≡"
    symbolMult = symbol "*" <|> symbol "↑"

arrTy :: (Monad m) => P m (LTy 'Parsing)
arrTy = instArrTy <|> normalArrTy
  where
    -- {{C}} -> t
    instArrTy = do
      c <- instBraces typeExpr
      void rightArrow
      t <- arrTy
      return $ Loc (location c <> location t) $ TInstArr c t

    normalArrTy = do
      t1 <- appTy
      m <- P.optional arr
      case m of
        Nothing -> return t1
        Just mk -> mk t1 <$> arrTy

    mkArr m e1 e2 = Loc (location e1 <> location e2) $ TArr m e1 e2
    arr =
      ( do
          void rightArrow
          pure $ \e1 e2 -> mkArr (noLoc $ TMult Omega) e1 e2
      )
        <|> ( do
                void lollipop
                pure $ \e1 e2 -> mkArr (noLoc $ TMult One) e1 e2
            )
        <|> ( do
                void $ symbol "#"
                m <- multiplicity
                void rightArrow
                pure $ \e1 e2 -> mkArr m e1 e2
            )

appTy :: (Monad m) => P m (LTy 'Parsing)
appTy = mkTApps <$> atomTy <*> P.many atomTy

mkTApps :: LTy 'Parsing -> [LTy 'Parsing] -> LTy 'Parsing
mkTApps = foldl (\t1 t2 -> Loc (location t1 <> location t2) (TApp t1 t2))

atomTy :: (Monad m) => P m (LTy 'Parsing)
atomTy =
  getSrcLoc >>= \start ->
    conTy start <|> varTy start <|> revTy start <|> parenTy <|> wTupleTy
  where
    conTy start = do
      c <- qconName
      end <- getSrcLoc
      sp
      return $ Loc (start <> end) $ TCon c

    varTy start = do
      x <- varName
      end <- getSrcLoc
      sp
      return $ Loc (start <> end) $ TVar x

    revTy start = do
      void $ P.try (P.string "rev" <* P.notFollowedBy P.alphaNumChar)
      end <- getSrcLoc
      sp
      return $ Loc (start <> end) $ TCon (BuiltIn nameTyRev)

-- | @()@, @(t)@, @(t : k)@ or a tuple type.
parenTy :: (Monad m) => P m (LTy 'Parsing)
parenTy = do
  start <- getSrcLoc
  void $ symbol "("
  r <-
    P.optional typeExpr >>= \case
      Nothing -> return $ Left []
      Just t ->
        (Right . (t,) <$> (symbol ":" *> kindExpr))
          <|> (Left . (t :) <$> P.many (comma *> typeExpr))
  void $ P.char ')'
  end <- getSrcLoc
  sp
  return $ case r of
    Right (t, k) -> Loc (start <> end) (TKind t k)
    Left ts -> mkTupleTy (Loc (start <> end) ts)

-- | A parenthesized type or a tuple type.
mkTupleTy :: Loc [LTy 'Parsing] -> LTy 'Parsing
mkTupleTy (Loc l [t]) = Loc l (TParens t)
mkTupleTy (Loc _ ts) =
  mkTApps (Loc (mconcat $ map location ts) (TCon (BuiltIn $ nameTyTuple $ length ts))) ts

wTupleTy :: (Monad m) => P m (LTy 'Parsing)
wTupleTy =
  mkWTupleTy <$> P.between (symbol "&(") (symbol ")") (typeExpr `P.sepBy` comma)

mkWTupleTy :: [LTy 'Parsing] -> LTy 'Parsing
mkWTupleTy ts =
  mkTApps (Loc (mconcat $ map location ts) (TCon (BuiltIn $ nameTyWTuple $ length ts))) ts

multiplicity :: (Monad m) => P m (LTy 'Parsing)
multiplicity = loc (symOne <|> symOmega <|> var) <* sp
  where
    symOne = TMult One <$ (symbol "1" <|> symbol "One")
    symOmega = TMult Omega <$ (symbol "ω" <|> symbol "Omega" <|> symbol "Many")
    var = TVar <$> varName

modul :: (Monad m) => P m (Module 'Parsing)
modul = do
  modDecl <- P.optional $ do
    void $ keyword "module"
    m <- L.lexeme sp moduleName
    es <- exportList
    void $ keyword "where"
    return (m, es)
  is <- importList
  ds <- topDecls
  let (m', es') = fromMaybe (ModuleName "Main", Nothing) modDecl
  return $ Module m' es' is ds

exportList :: (Monad m) => P m (Maybe [Export 'Parsing])
exportList =
  P.optional $ parens (surfaceName `P.sepEndBy` comma)

surfaceName :: (Monad m) => P m (Loc SurfaceName)
surfaceName = loc (P.try qconName <|> qvarName)

importList :: (Monad m) => P m [Import 'Parsing]
importList = P.many singleImport

singleImport :: (Monad m) => P m (Import 'Parsing)
singleImport = do
  void $ keyword "import"
  Import <$> L.lexeme sp moduleName <*> impNames
  where
    impNames = P.optional (parens $ surfaceName `P.sepEndBy` comma)

topDecls :: (Monad m) => P m (Decls 'Parsing (Loc (TopDecl 'Parsing)))
topDecls = Decls () <$> P.many topDecl

topDecl :: (Monad m) => P m (Loc (TopDecl 'Parsing))
topDecl = typeDecl <|> dataDecl <|> externalDecl <|> (fmap DDecl <$> localDecl) <|> classDecl <|> instanceDecl <|> effectDecl
  where
    tyLHS = do
      c <- L.lexeme sp conName
      bs <- P.many tyBinder
      return (c, bs)

    dataDecl = loc $ do
      void $ keyword "data"
      (c, bs) <- tyLHS
      gadtDecl c bs <|> normalDecl c bs
      where
        normalDecl c bs = do
          void $ symbol "="
          DData Ordinary c bs <$> (P.try cdecl <|> gadtCDecl bs) `P.sepBy1` symbol "|"

        gadtDecl c bs = do
          void $ keyword "where"
          cs <- P.many (keyword "sig" *> gadtCDecl bs)
          void $ keyword "end"
          return $ DData Ordinary c bs cs

    -- external sig x : t / external data T x1 ... xn
    externalDecl = loc $ do
      void $ keyword "external"
      externalData <|> externalSig
      where
        externalData = do
          void $ keyword "data"
          (c, bs) <- tyLHS
          return $ DData External c bs []
        externalSig = DDecl . unLoc <$> sigDecl External

    gadtCDecl bs = do
      start <- getSrcLoc
      c <- conName <* sp
      void $ symbol ":"
      ef <- P.optional forallBinders
      ty <- maybe id mkForalls ef <$> arrTy
      return $ Loc (start <> location ty) $ GeneralC c (introForAllExcept (map tyBinderName bs) ty)

    typeDecl = loc $ do
      void $ keyword "type"
      (c, bs) <- tyLHS
      void $ symbol "="
      DType c bs <$> typeExpr

    cdecl = do
      start <- getSrcLoc
      c <- conName <* sp
      ts <- P.many atomTy
      return $ Loc (start <> mconcat (map location ts)) $ NormalC c ts
    
      

localDecls :: (Monad m) => P m (Decls 'Parsing (LDecl 'Parsing))
localDecls = Decls () <$> P.many localDecl

localDecl :: (Monad m) => P m (LDecl 'Parsing)
localDecl = localDeclWith introForAll

-- | 'localDecl' whose signatures are quantified by the given function.
localDeclWith :: (Monad m) => (LTy 'Parsing -> LTy 'Parsing) -> P m (LDecl 'Parsing)
localDeclWith quant = defDecl <|> sigDeclWith Ordinary quant <|> fixityDecl

defDecl :: (Monad m) => P m (LDecl 'Parsing)
defDecl = do
  start <- getSrcLoc
  void $ keyword "def"
  x <- varOpName
  sp
  ds <- defBody `P.sepBy1` symbol "|"
  return $ Loc (start <> compLoc ds) $ DDef x ds
  where
    compLoc =
      foldr
        ( \(ps, c) r ->
            mconcat [location p | p <- ps]
              <> locationClause c
              <> r
        )
        mempty
    locationClause (Clause e ws e') =
      location e <> locationDecls ws <> maybe mempty location e'

    locationDecls (Decls _ ds) = mconcat $ map location ds
    locationDecls (HDecls _ dss) = mconcat $ map (mconcat . map location) dss

defBody :: (Monad m) => P m ([LPat 'Parsing], Clause 'Parsing)
defBody = do
  ps <- P.many simplePat
  void $ symbol "="
  c <- clause
  return (ps, c)

sigDecl :: (Monad m) => Linkage -> P m (LDecl 'Parsing)
sigDecl lk = sigDeclWith lk introForAll

sigDeclWith :: (Monad m) => Linkage -> (LTy 'Parsing -> LTy 'Parsing) -> P m (LDecl 'Parsing)
sigDeclWith lk quant = do
  start <- getSrcLoc
  void $ keyword "sig"
  x <- varOpName
  sp
  void $ symbol ":"
  t <- quant <$> typeExpr
  return (Loc (start <> location t) $ DSig lk x t)

fixityDecl :: (Monad m) => P m (LDecl 'Parsing)
fixityDecl = do
  start <- getSrcLoc
  void $ keyword "fixity"
  o <- op <* sp
  n <- L.decimal <* sp
  a <- fromMaybe N <$> P.optional assoc
  end <- getSrcLoc
  return $ Loc (start <> end) $ DFixity o (Prec n) a
  where
    assoc =
      (keyword "left" >> return L)
        <|> (keyword "right" >> return R)

opExpr :: (Monad m) => P m (LExp 'Parsing)
opExpr =
  foldl (\a f -> f a)
    <$> funExpr
    <*> P.many ((\o e2 e1 -> lop o e1 e2) <$> (qop <* sp) <*> funExpr)
  where
    lop o e1 e2 = Loc (location e1 <> location e2) $ Op () o e1 e2

funExpr :: (Monad m) => P m (LExp 'Parsing)
funExpr =
  getSrcLoc >>= \startLoc ->
    ( do
        void lambda
        ps <- P.some simplePat
        void rightArrow
        e <- expr
        return $ Loc (startLoc <> location e) $ Abs ps e
    )
      <|> P.try
        ( do
            void $ keyword "let"
            decls <- localDecls
            void $ keyword "in"
            e <- expr
            return $ Loc (startLoc <> location e) $ Let decls e
        )
      <|> ( do
              void $ keyword "let"
              p <- pat
              void leftArrow
              e1 <- expr
              void $ keyword "in"
              e2 <- expr
              return $ Loc (startLoc <> location e2) $ Let1 p e1 e2
          )
      <|> ( do
              void $ keyword "case"
              e0 <- expr
              void $ keyword "of"
              alts <- alternatives
              void $ keyword "end"
              endLoc <- getSrcLoc
              return $ Loc (startLoc <> endLoc) $ Case e0 alts
          )
      <|> ( do
              void $ keyword "revdo"
              as <- assignment `P.endBy` semicolon
              void $ keyword "in"
              e <- expr
              return $ Loc (startLoc <> location e) $ RDO as e
          )
      <|> ( do
              k <- (DoEffectR <$ keyword "doR") <|> (DoMonad <$ keyword "do")
              ss <- doStatement `P.sepEndBy` semicolon
              void $ keyword "in"
              e <- expr
              return $ Loc (startLoc <> location e) $ Do () k ss e
          )
      <|> appExpr
  where
    doStatement = P.try ((\(p, e) -> (Just p, e)) <$> assignment) <|> ((Nothing,) <$> expr)

appExpr :: (Monad m) => P m (LExp 'Parsing)
appExpr =
  foldl (\f (l, a) -> Loc (location f <> l) (App f a))
    <$> withLoc simpleExpr
    <*> P.many (withLoc argExpr)
  where
    argExpr startLoc =
      ( do
          e <- instBraces expr
          return (startLoc <> location e, InstArg e)
      )
        <|> (\e -> (location e, ExplicitArg e)) <$> simpleExpr startLoc

lapp :: Loc (Exp p) -> Loc (Exp p) -> Loc (Exp p)
lapp e1 e2 = Loc (location e1 <> location e2) $ App e1 (ExplicitArg e2)

simpleExpr :: (Monad m) => SrcSpan -> P m (LExp 'Parsing)
simpleExpr startLoc =
  literal
    <|> pinExpr
    <|> liftExpr
    <|> unliftExpr
    <|> P.try rconExpr
    <|> conExpr
    <|> varExpr
    <|> tupleExpr
    <|> P.try wTupleExpr
    <|> P.try wProjExpr
    <|> misplacedInstArg
  where
    misplacedInstArg =
      failAtSymbol "{{" "An instance argument {{e}} can be written only as an argument of an application, as in `f {{e}}` (not parenthesized)."

    withEnd t = do
      endLoc <- getSrcLoc
      return $ Loc (startLoc <> endLoc) t

    withEndSp t = do
      endLoc <- getSrcLoc
      sp
      return $ Loc (startLoc <> endLoc) t

    pinExpr = do
      void $ keyword "pin"
      withEnd RPin

    liftExpr = do
      void $ keyword "lift"
      withEnd Lift

    unliftExpr = do
      void $ keyword "unlift"
      withEnd Unlift

    conExpr = do
      c <- qconName
      withEndSp $ Con c

    rconExpr = do
      void $ keyword "rev"
      c <- qconName
      withEndSp $ RCon c

    varExpr = do
      x <- qvarOpName
      withEndSp $ Var x

    wProjExpr = do
      _ <- P.char '&'
      i <- L.decimal
      _ <- P.char '_'
      n <- L.decimal
      when (n <= 0) $ fail "n of &i_n must be positive"
      when (i < 0) $ fail "i of &i_n must be non-negative"
      when (i >= n) $ fail "&i_n must satisfy i < n"
      withEndSp $ WProj i n

tupleExpr :: (Monad m) => P m (LExp 'Parsing)
tupleExpr = do
  p <- P.optional (keyword "rev")
  es <- parens (expr `P.sepBy` comma)
  case p of
    Just _ ->
      case es of
        [_] -> fail "A reversible single tuple is not allowed, and is not often intended."
        _ -> pure $ mkTupleExpR es
    Nothing -> pure $ mkTupleExp es

wTupleExpr :: (Monad m) => P m (LExp 'Parsing)
wTupleExpr = do
  -- p <- P.optional (keyword "rev")
  es <- P.between (symbol "&(") (symbol ")") (expr `P.sepBy` comma)
  pure $ mkWTupleExp (mconcat $ map location es) es

mkTuplePat :: [Loc (Pat 'Parsing)] -> Loc (Pat 'Parsing)
mkTuplePat [p] = p
mkTuplePat ps =
  Loc (mconcat $ map location ps) $
    PCon (BuiltIn $ nameTuple $ length ps) ps

mkTupleExp :: [Loc (Exp 'Parsing)] -> Loc (Exp 'Parsing)
mkTupleExp [e] = Loc (location e) $ Parens e
mkTupleExp es =
  foldl lapp (noLoc $ Con $ BuiltIn $ nameTuple (length es)) es

mkTupleExpR :: [Loc (Exp 'Parsing)] -> Loc (Exp 'Parsing)
mkTupleExpR [e] = Loc (location e) $ Parens e
mkTupleExpR es =
  foldl lapp (noLoc $ RCon $ BuiltIn $ nameTuple (length es)) es

mkWTupleExp :: SrcSpan -> [Loc (Exp 'Parsing)] -> Loc (Exp 'Parsing)
mkWTupleExp l es = Loc l $ WTup es
literal :: (Monad m) => P m (LExp 'Parsing)
literal =
  loc $
    fmap Lit $
      intLit
        <|> charLit
  where
    intLit = LitInt <$> (L.decimal <* sp)
    charLit = fmap LitChar $ do
      void $ P.char '\''
      c <- L.charLiteral
      void $ P.char '\''
      void sp
      return c

alternatives :: (Monad m) => P m [(LPat 'Parsing, Clause 'Parsing)]
alternatives = do
  void $ P.optional (symbol "|")
  alt `P.sepBy` symbol "|"

alt :: (Monad m) => P m (LPat 'Parsing, Clause 'Parsing)
alt = do
  p <- pat
  void rightArrow
  c <- clause
  return (p, c)

clause :: (Monad m) => P m (Clause 'Parsing)
clause = do
  e <- expr
  w <- P.optional withExpr
  d <- whereClause
  return $ Clause e d w

withExpr :: (Monad m) => P m (LExp 'Parsing)
withExpr = keyword "with" >> expr

whereClause :: (Monad m) => P m (Decls 'Parsing (LDecl 'Parsing))
whereClause = whereClauseWith introForAll

-- | 'whereClause' whose signatures are quantified by the given function.
whereClauseWith :: (Monad m) => (LTy 'Parsing -> LTy 'Parsing) -> P m (Decls 'Parsing (LDecl 'Parsing))
whereClauseWith quant = do
  r <- P.optional $ do
    void $ keyword "where"
    ds <- Decls () <$> P.many (localDeclWith quant)
    void $ keyword "end"
    return ds
  case r of
    Just ds -> return ds
    Nothing -> return $ Decls () []

-- class C a1 ... an [extends S1, ..., Sm] [where ... end]
classDecl :: (Monad m) => P m (Loc (TopDecl 'Parsing))
classDecl = loc $ do
  void $ keyword "class"
  c <- L.lexeme sp conName
  bs <- P.many classBinder
  sups <- fromMaybe [] <$> P.optional (keyword "extends" *> appTy `P.sepBy1` comma)
  d <- whereClauseWith (introForAllExcept (map (tyBinderName . snd) bs))
  return $ DClass c bs sups d
  where
    classBinder = P.try (parens outBinder) <|> ((InParam,) <$> tyBinder)
    outBinder = do
      void $ keyword "out"
      x <- L.lexeme sp varName
      mk <- P.optional (symbol ":" *> kindExpr)
      return (OutParam, TyBinder x mk)

-- effect {{H1}} -> ... -> {{Hk}} -> R a1 ... an via T [using e1, ..., em]
effectDecl :: (Monad m) => P m (Loc (TopDecl 'Parsing))
effectDecl = loc $ do
  void $ keyword "effect"
  hs <- P.many (instBraces typeExpr <* rightArrow)
  r <- L.lexeme sp conName
  bs <- P.many tyBinder
  void $ keyword "via"
  t <- appTy
  us <- fromMaybe [] <$> P.optional (keyword "using" *> expr `P.sepBy1` comma)
  return $ DEffect hs r bs t us

-- instance [x :] {{S1}} -> ... -> C t1 ... tn [where ... end]
instanceDecl :: (Monad m) => P m (Loc (TopDecl 'Parsing))
instanceDecl = loc $ do
  void $ keyword "instance"
  x <- P.optional $ P.try (L.lexeme sp varName <* symbol ":")
  ty <- introForAll <$> typeExpr
  d <- whereClause
  return $ DInst x ty d
