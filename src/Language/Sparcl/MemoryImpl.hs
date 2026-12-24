{-# LANGUAGE LambdaCase #-}

-- | The implementations of the external values of Base.Memory.
module Language.Sparcl.MemoryImpl (
  memoryValues,
  memoryTypes,
) where

import qualified Data.Map as M
import qualified Data.Set as S
import qualified Data.Vector as V
import qualified Data.Vector.Mutable as MV

import Control.Monad (unless)
import Control.Monad.IO.Class (liftIO)

import Language.Sparcl.EffectImpl (applyV, unPair, unRes)
import Language.Sparcl.Exception (cannotHappen, rtError)
import Language.Sparcl.Literal
import Language.Sparcl.Name
import Language.Sparcl.Pretty hiding ((<$>))
import Language.Sparcl.Value

memoryModule :: ModuleName
memoryModule = ModuleName "Base.Memory"

nameInMemory :: String -> Name
nameInMemory s = let bn = User s in Original memoryModule bn (Qual memoryModule bn)

memoryValues :: M.Map Name Value
memoryValues =
  M.fromList
    [ (nameInMemory "pureMem", memPure)
    , (nameInMemory "bindMem", memBind)
    , (nameInMemory "runMem", memRun)
    , (nameInMemory "generate", memGenerate)
    , (nameInMemory "readIArrayAt", memReadIArrayAt)
    , (nameInMemory "lengthIArray", memLengthIArray)
    , (nameInMemory "lengthMArray", memLengthMArray)
    , (nameInMemory "freezeBij", memFreezeBij)
    , (nameInMemory "sliceAtBij", memSliceAtBij)
    , (nameInMemory "freeRefBij", memFreeRefBij)
    , (nameInMemory "takeRefBij", memTakeRefBij)
    ]

memoryTypes :: S.Set Name
memoryTypes = S.fromList (map nameInMemory ["Mem", "MArray", "IArray", "Ref", "RefHole"])

conMemBij :: Name
conMemBij = nameInMemory "MemBij"

pair :: Value -> Value -> Value
pair v1 v2 = VCon (nameTuple 2) [v1, v2]

unHeapState :: Value -> HeapState
unHeapState (VHSt hs) = hs
unHeapState _ = cannotHappen $ text "Not a heap state"

unInt :: Value -> Int
unInt (VLit (LitInt n)) = n
unInt _ = cannotHappen $ text "Not an integer"

unBool :: Value -> Bool
unBool (VCon c []) | c == conTrue = True
unBool (VCon c []) | c == conFalse = False
unBool _ = cannotHappen $ text "Not a boolean"

unTriple :: Value -> (Value, Value, Value)
unTriple (VCon c [v1, v2, v3]) | c == nameTuple 3 = (v1, v2, v3)
unTriple _ = cannotHappen $ text "Not a triple"

unMArray :: Value -> (HeapStateAddr, Int, Int)
unMArray (VMArray a o n) = (a, o, n)
unMArray _ = cannotHappen $ text "Not a mutable array"

unIArray :: Value -> V.Vector Value
unIArray (VIArray v) = v
unIArray _ = cannotHappen $ text "Not an immutable array"

unRef :: Value -> HeapStateAddr
unRef (VRef a) = a
unRef _ = cannotHappen $ text "Not a reference"

lookupArray :: HeapStateAddr -> HeapState -> Eval (MV.IOVector Value)
lookupArray a hs =
  lookupHeapState a hs >>= \case
    HSArray mv -> pure mv
    HSRef _ -> cannotHappen $ text "Not an array at" <+> ppr a

lookupRef :: HeapStateAddr -> HeapState -> Eval Value
lookupRef a hs =
  lookupHeapState a hs >>= \case
    HSRef v -> pure v
    HSArray _ -> cannotHappen $ text "Not a reference at" <+> ppr a

applyEq :: Value -> Value -> Value -> Eval Bool
applyEq eq x y = do
  eq' <- applyV eq x
  unBool <$> applyV eq' y

checkIndex :: String -> Int -> Int -> Eval ()
checkIndex s i n =
  unless (0 <= i && i < n) $
    rtError $ text s <> text ": the index" <+> ppr i <+> text "is out of range for the length" <+> ppr n

-- | The MemBij made of operations on the heap.
memBij :: (Value -> HeapState -> Eval (Value, HeapState)) -> (Value -> HeapState -> Eval (Value, HeapState)) -> Value
memBij opF opB = VCon conMemBij [VFun (pure . mem opF), VFun (pure . mem opB)]
  where
    mem op v = VFun $ \vh -> do
      (v', hs) <- op v (unHeapState vh)
      pure $ pair v' (VHSt hs)

-- A computation of Mem a is a function from a heap state to a pair of a value
-- of a and a heap state.

-- | pureMem : a -> Mem a
memPure :: Value
memPure = VFun $ \va -> pure $ VFun $ \vh -> pure $ pair va vh

-- | bindMem : Mem a -> (a -> Mem b) -> Mem b
memBind :: Value
memBind = VFun $ \vm -> pure $ VFun $ \k -> pure $ VFun $ \vh -> do
  (va, vh') <- unPair <$> applyV vm vh
  vm' <- applyV k va
  applyV vm' vh'

-- | runMem : Mem a -> a
memRun :: Value
memRun = VFun $ \vm -> do
  (va, vh) <- unPair <$> applyV vm (VHSt emptyHeapState)
  let hs = unHeapState vh
  unless (isEmptyHeapState hs) $
    rtError $ text "runMem: the heap is not empty at the end:" <+> pprHeapState hs
  pure va

-- | generate : (a # p -> a # q -> Bool) -> Int -> (Int # r -> a) -> rev () -o rev (IArray a)
memGenerate :: Value
memGenerate = VFun $ \eq -> pure $ VFun $ \vn -> pure $ VFun $ \g -> pure $ VFun $ \ru -> do
  let n = unInt vn
  let (fu, bu) = unRes ru
  let f' r = do
        _ <- fu r
        VIArray <$> V.generateM n (applyV g . VLit . LitInt)
  let b' v = do
        let iv = unIArray v
        unless (V.length iv == n) $
          rtError $ text "generate (backward): the length" <+> ppr (V.length iv) <+> text "is not" <+> ppr n
        V.iforM_ iv $ \i x -> do
          y <- applyV g (VLit (LitInt i))
          ok <- applyEq eq x y
          unless ok $
            rtError $ text "generate (backward): the element" <+> ppr x <+> text "at" <+> ppr i <+> text "is not" <+> ppr y
        bu (VCon nameUnit [])
  pure $ VRes f' b'

-- | readIArrayAt : (a # p -> a # q -> Bool) -> Int -> rev (IArray a) -o rev (a, IArray a)
memReadIArrayAt :: Value
memReadIArrayAt = VFun $ \eq -> pure $ VFun $ \vi -> pure $ VFun $ \ra -> do
  let i = unInt vi
  let (fa, ba) = unRes ra
  let f' r = do
        va <- fa r
        let iv = unIArray va
        checkIndex "readIArrayAt (forward)" i (V.length iv)
        pure $ pair (iv V.! i) va
  let b' v = do
        let (x, va) = unPair v
        let iv = unIArray va
        checkIndex "readIArrayAt (backward)" i (V.length iv)
        ok <- applyEq eq x (iv V.! i)
        unless ok $
          rtError $ text "readIArrayAt (backward): the element" <+> ppr x <+> text "is not" <+> ppr (iv V.! i)
        ba va
  pure $ VRes f' b'

-- | lengthIArray : rev (IArray a) -o rev (Int, IArray a)
memLengthIArray :: Value
memLengthIArray = VFun $ \ra -> do
  let (fa, ba) = unRes ra
  let f' r = do
        va <- fa r
        pure $ pair (VLit (LitInt (V.length (unIArray va)))) va
  let b' v = do
        let (vn, va) = unPair v
        let n = V.length (unIArray va)
        unless (unInt vn == n) $
          rtError $ text "lengthIArray (backward): the length" <+> ppr n <+> text "is not" <+> ppr vn
        ba va
  pure $ VRes f' b'

-- | lengthMArray : rev (MArray a) -o rev (Int, MArray a)
memLengthMArray :: Value
memLengthMArray = VFun $ \ra -> do
  let (fa, ba) = unRes ra
  let f' r = do
        va <- fa r
        let (_, _, n) = unMArray va
        pure $ pair (VLit (LitInt n)) va
  let b' v = do
        let (vn, va) = unPair v
        let (_, _, n) = unMArray va
        unless (unInt vn == n) $
          rtError $ text "lengthMArray (backward): the length" <+> ppr n <+> text "is not" <+> ppr vn
        ba va
  pure $ VRes f' b'

-- | freezeBij : MemBij (MArray a) (IArray a)
memFreezeBij :: Value
memFreezeBij = memBij fwd bwd
  where
    fwd va hs = do
      let (a, _, n) = unMArray va
      mv <- lookupArray a hs
      unless (MV.length mv == n) $
        rtError $ text "freeze:" <+> ppr va <+> text "is not the whole array of length" <+> ppr (MV.length mv)
      iv <- liftIO $ V.freeze mv
      pure (VIArray iv, removeHeapState a hs)
    bwd vi hs = do
      let iv = unIArray vi
      mv <- liftIO $ V.thaw iv
      let (hs', a) = extendHeapState (HSArray mv) hs
      pure (VMArray a 0 (V.length iv), hs')

-- | sliceAtBij : Int -> MemBij (MArray a) (MArray a, a, MArray a)
memSliceAtBij :: Value
memSliceAtBij = VFun $ \vi -> pure $ memBij (fwd (unInt vi)) (bwd (unInt vi))
  where
    fwd i va hs = do
      let (a, o, n) = unMArray va
      checkIndex "sliceAt (forward)" i n
      mv <- lookupArray a hs
      x <- liftIO $ MV.read mv (o + i)
      pure (VCon (nameTuple 3) [VMArray a o i, x, VMArray a (o + i + 1) (n - i - 1)], hs)
    bwd i v hs = do
      let (vl, x, vr) = unTriple v
      let (a1, o1, n1) = unMArray vl
      let (a3, o3, n3) = unMArray vr
      unless (a1 == a3 && n1 == i && o1 + n1 + 1 == o3) $
        rtError $ text "sliceAt (backward):" <+> ppr vl <+> text "and" <+> ppr vr <+> text "do not surround the index" <+> ppr i
      mv <- lookupArray a1 hs
      liftIO $ MV.write mv (o1 + i) x
      pure (VMArray a1 o1 (n1 + n3 + 1), hs)

-- | freeRefBij : MemBij (Ref a) a
memFreeRefBij :: Value
memFreeRefBij = memBij fwd bwd
  where
    fwd vr hs = do
      let a = unRef vr
      v <- lookupRef a hs
      pure (v, removeHeapState a hs)
    bwd v hs = do
      let (hs', a) = extendHeapState (HSRef v) hs
      pure (VRef a, hs')

-- | takeRefBij : MemBij (Ref a) (RefHole a, a)
memTakeRefBij :: Value
memTakeRefBij = memBij fwd bwd
  where
    fwd vr hs = do
      v <- lookupRef (unRef vr) hs
      pure (pair vr v, hs)
    bwd vp hs = do
      let (vh, v) = unPair vp
      let a = unRef vh
      _ <- lookupRef a hs
      pure (VRef a, updateHeapState a (HSRef v) hs)
