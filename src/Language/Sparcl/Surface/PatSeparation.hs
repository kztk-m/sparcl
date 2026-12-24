-- | Separation of a pattern into its non-rev part and its rev / rev*
--   subpatterns, and the grouping of alternatives by the non-rev part.
module Language.Sparcl.Surface.PatSeparation (
  CPat (..),
  RevPart (..),
  separatePat,
  groupAlts,
  makeTuplePatS,
) where

import Data.Function (on)
import Data.List (groupBy)

import Language.Sparcl.Pretty
import Language.Sparcl.SrcLoc
import qualified Language.Sparcl.Surface.Syntax as S
import Language.Sparcl.Typing.TCMonad (tupleConTy)
import qualified Language.Sparcl.Typing.Type as T

-- | The non-rev part of a pattern; the rev / rev* subpatterns are holes.
data CPat
  = CPHole
  | CPVar !S.Name
  | CPCon !S.Name ![CPat]
  --          | CPBang CPat
  deriving (Eq, Show)

instance Pretty CPat where
  pprPrec _ CPHole = text "_"
  pprPrec _ (CPVar n) = ppr n
  pprPrec _ (CPCon n []) = ppr n
  pprPrec k (CPCon n ps) = parensIf (k > 0) $ ppr n <+> hsep (map (pprPrec 1) ps)

--  pprPrec _ (CPBang p)   = text "!" <> pprPrec 1 p

-- | A subpattern in a hole of a 'CPat'.
data RevPart
  = -- | @rev p@
    RevPart !(S.LPat 'S.TypeCheck)
  | -- | @rev* p@, with the EffectR hole of its binding
    RevStarPart !(S.XPREVStar 'S.TypeCheck) !(S.LPat 'S.TypeCheck)

-- | 'separatePat' separate a unidirectional pattern from a pattern.
--   For example, for a patter @Cons a (rev b)@, it returns
--   @Cons a _@ and @[b]@. Extracted reversible patterns are ordered
--   from left-to-right. For example, for @Cons (rev a) (rev* b)@
--   it generates @Cons _ _@ and @[a,b]@.
separatePat :: S.LPat 'S.TypeCheck -> (CPat, [RevPart])
separatePat pat = go False (unLoc pat)
  where
    go _ (S.PVar (x, _ty)) = (CPVar x, [])
    go b (S.PCon (c, _ty) ps) =
      let (ps', subs) = gos b ps
      in  (CPCon c ps', subs)
    go _ (S.PREV p) = (CPHole, [RevPart p])
    go _ (S.PREVStar h p) = (CPHole, [RevStarPart h p])
    go _ (S.PWild (x, _ty)) =
      -- (if b then CPVar x else CPBang (CPVar x), [])
      (CPVar x, [])
    go b (S.PInst p) = go b (unLoc p)
    -- go _ (S.PBang p) =
    --   let (p', subs) = go True (unLoc p)
    --   in (CPBang p', subs)

    gos _ [] = ([], [])
    gos b (p : ps) =
      let (p', subsP) = go b (unLoc p)
          (ps', subsPs) = gos b ps
      in  (p' : ps', subsP ++ subsPs)

-- | Groups consecutive alternatives that have the same non-rev part.
groupAlts :: [(S.LPat 'S.TypeCheck, a)] -> [[(CPat, [RevPart], a)]]
groupAlts alts =
  groupBy
    ((==) `on` (\(cp, _, _) -> cp))
    [(cp, subs, a) | (p, a) <- alts, let (cp, subs) = separatePat p]

makeTuplePatS :: [S.LPat 'S.TypeCheck] -> S.LPat 'S.TypeCheck
makeTuplePatS [p] = p
makeTuplePatS ps = noLoc (S.PCon (S.nameTuple len, T.conTy2Ty $ tupleConTy len) ps)
  where
    len = length ps
