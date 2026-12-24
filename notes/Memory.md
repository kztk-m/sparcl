The Memory Effect `Base.Memory`
===============================

Author: Claude (Anthropic)

This note describes the standard module `Base.Memory` (branch `rev-extension`).
It provides a monad `Mem` over a hidden heap of mutable arrays and references, as Haskell's `ST` or `IO`, and its reversible version `MemR`, an effect over `rev` (see `notes/Effect.md`).
It is ported from an earlier implementation of arrays on the branch `rebase-master`, where the reversible monad was a primitive type; here it is made by an effect declaration.
The examples are `Examples/MemoryRun.sparcl`, `Examples/MemoryArray.sparcl`, `Examples/MemoryArrayPrograms.sparcl` and `Examples/MemoryRef.sparcl`, which are evaluated by the test suite.


Overview
--------

`Base.Memory` is the file `sparcl_stdlib/Base/Memory.sparcl`; like `Base.Internal`, it is imported explicitly.

```
import Base.Memory

sig incRef : rev (Ref Int) -o MemR (Ref Int)
def incRef = modifyRef (\x -> lift (\n -> n + 1) (\n -> n - 1) x)

sig incTwice : rev Int -o MemR Int
def incTwice x = bindR (newRef x) (\r -> bindR (incRef r) (\r -> bindR (incRef r) freeRef))

def t2 = runMem (fwdMem (unliftE incTwice) 10)   -- 12
def t3 = runMem (bwdMem (unliftE incTwice) 12)   -- 10
```

* `Mem a` is an ordinary (non-linear, non-reversible) monad over the heap; it is an instance of `Functor`, `Applicative` and `Monad` of `Base`.
* `MemR a` is the reversible version, declared by `effect MemR via MemBij`.
* `MemBij a b` is a pair of computations of `Mem` inverse to each other, the arrow of `MemR`.
* `unliftE` turns a computation of `MemR` into a `MemBij`, `fwdMem` and `bwdMem` project its computations of `Mem`, and `runMem` runs them.


`Mem` and `runMem`
------------------

`Mem` is an external type.
A computation of `Mem a` is a function from a heap state to a pair of a value of `a` and a heap state.
Its `pure` and `bind` are the external values `pureMem` and `bindMem`, which are not exported; the instances call them.

`runMem : Mem a -> a` runs a computation from the empty heap and checks that the heap is empty at the end (`runMem: the heap is not empty at the end: ...`, `TestCases/RuntimeError3.sparcl`).
This check is the only one against handles escaping `runMem`; there is no region type parameter as in `ST`.


`MemR` and `MemBij`
-------------------

```
data MemBij a b = MemBij (a -> Mem b) (b -> Mem a)

effect MemR via MemBij
```

The instances of the classes of `Base.Internal` for `MemBij` are written in Sparcl with `pureMem` and `bindMem`, as those for `Bij` in `Base.Internal`; `internalArr (Bij f g)` makes the computations `pure (f x)` and `pure (g y)`.
The effect declaration makes the instances of `EffectR`, `InvertibleEffectR`, `PinnableEffectR` and `LiftableEffectR MemR MemBij`.

The primitive operations on the heap are values of `MemBij`, implemented by the processor: `freezeBij`, `sliceAtBij`, `freeRefBij` and `takeRefBij`, which are not exported.
The module defines the operations of `MemR` by `liftE`, as `sliceAt i = liftE (sliceAtBij i)`; `unliftE` gives the arrows back.

The constructor `MemBij` is exported, so a user can lift any pair of computations with `liftE`:

```
sig addMR : Int -> rev Int -o MemR Int
def addMR n = liftE (MemBij (\x -> pure (x + n)) (\y -> pure (y - n)))
```

That the two computations are inverse is not checked, as for `lift`; a wrong pair may also leave the heap inconsistent, so that an unrelated operation fails at run time.


The heap
--------

The heap state is a value threaded through the computations of `Mem` (`VHSt` in `Value.hs`): the next address and a map from addresses to units.
A unit is a mutable array (`IOVector Value`, updated in place) or the content of a reference (a value, replaced in the map).
When the heap becomes empty, addresses start again from 0, as in the earlier implementation.

The heap is used single-threaded: `rev` values are linear, and a computation of `Mem` is built only by `pure`, `bind` and the operations, so a heap state cannot be duplicated.
Reaching an element looks up the map (logarithmic in the number of live arrays and references) and then indexes the vector (constant time).


Immutable arrays
----------------

`IArray a` is an immutable array (a `Vector`), an ordinary value outside the heap.

| Value | Type | |
| --- | --- | --- |
| `generate` | `(a # p -> a # q -> Bool) -> Int -> (Int # r -> a) -> rev () -o rev (IArray a)` | external; checks backward that the elements are the generated ones |
| `deleteIArray` | `(a # p -> a # q -> Bool) -> Int -> (Int # r -> a) -> rev (IArray a) -o rev ()` | the inverse of `generate` |
| `readIArrayAt` | `(a # p -> a # q -> Bool) -> Int -> rev (IArray a) -o rev (a, IArray a)` | external; checks backward that the element is the one at the index |
| `lengthIArray` | `rev (IArray a) -o rev (Int, IArray a)` | external |
| `checkLengthIArray` | `rev Int -o rev (IArray a) -o rev (IArray a)` | the inverse of `lengthIArray` |


Mutable arrays
--------------

`MArray a` is a handle of a slice of an array in the heap: an address, an offset and a length (`VMArray`).
Slicing makes new handles and does not copy.

| Value | Type | |
| --- | --- | --- |
| `freeze` | `rev (MArray a) -o MemR (IArray a)` | `liftE` of an external `MemBij`; copies a whole array out of the heap and removes it |
| `thaw` | `rev (IArray a) -o MemR (MArray a)` | the inverse of `freeze`: copies an array into the heap |
| `sliceAt` | `Int -> rev (MArray a) -o MemR (MArray a, a, MArray a)` | `liftE` of an external `MemBij`; splits a slice around the element at an index, which it reads forward and writes back backward |
| `combineAt` | `Int -> rev (MArray a, a, MArray a) -o MemR (MArray a)` | the inverse of `sliceAt` |
| `lengthMArray` | `rev (MArray a) -o rev (Int, MArray a)` | external; the length of the handle |
| `checkLengthMArray` | `rev Int -o rev (MArray a) -o rev (MArray a)` | the inverse of `lengthMArray` |
| `modifyMArrayAt` | `Int -> (rev a -o rev a) -o rev (MArray a) -o MemR (MArray a)` | by `sliceAt` and `combineAt` |
| `swapMArrayAt` | `Int -> rev a -o rev (MArray a) -o MemR (a, MArray a)` | by `sliceAt` and `combineAt` |
| `newMArray` | `(a # p -> a # q -> Bool) -> Int -> a -> rev () -o MemR (MArray a)` | by `generate` and `thaw` |
| `freeMArray` | `(a # p -> a # q -> Bool) -> Int -> a -> rev (MArray a) -o MemR ()` | the inverse of `newMArray` |
| `readMArrayAt` | `Int -> MArray a -> Mem a` | the forward computation of `sliceAt` |
| `writeMArrayAt` | `Int -> a -> MArray a -> Mem ()` | the forward computation of `swapMArrayAt` |

`freeze` requires the handle to cover the whole array; `sliceAt` checks the index forward and, backward, that the two slices surround it (`TestCases/RuntimeError4.sparcl`).
`Examples/MemoryArrayPrograms.sparcl` ports a reversal and a map from the earlier examples; the map branches on the length with a case built from `pin` and `pinE` (`rcaseMFun`, defined in the example).


References
----------

`Ref a` is a handle (an address) of a value in the heap (`VRef`).
`RefHole a` is a reference whose content is taken; it has the same representation, and only the types tell them apart.

| Value | Type | |
| --- | --- | --- |
| `freeRef` | `rev (Ref a) -o MemR a` | `liftE` of an external `MemBij`; removes a reference from the heap |
| `newRef` | `rev a -o MemR (Ref a)` | the inverse of `freeRef` |
| `takeRef` | `rev (Ref a) -o MemR (RefHole a, a)` | `liftE` of an external `MemBij`; reads the content forward and writes it back backward |
| `putRef` | `rev (RefHole a, a) -o MemR (Ref a)` | the inverse of `takeRef` |
| `modifyRef` | `(rev a -o rev a) -o rev (Ref a) -o MemR (Ref a)` | by `takeRef` and `putRef` |
| `swapRef` | `rev a -o rev (Ref a) -o MemR (a, Ref a)` | by `takeRef` and `putRef` |
| `readRef` | `Ref a -> Mem a` | the forward computation of `takeRef` |
| `writeRef` | `a -> Ref a -> Mem ()` | the forward computation of `swapRef` |

The function given to `modifyRef` is a `rev` function and has no effect, so it cannot touch the reference it modifies, as in Janus a variable cannot occur on the right of its own update.
A modification by another value pins that value with `pinE` (`addFrom` in `Examples/MemoryRef.sparcl`).


Non-linear operations
---------------------

The operations of `Mem` on the heap are not primitives: they are the forward computations of the reversible ones, projected with `unliftE` and `fwdMem`, with part of the result dropped.
This works because the forward computations of `sliceAt` and `takeRef` only read.


Printing
--------

| Value | Printed as |
| --- | --- |
| immutable array | `[\| 0, 10, 20 \|]` (`[\| \|]` when empty), broken into lines when long |
| mutable array | `<mutable array #3[2, 5)>`: address 3, from offset 2 to 5 |
| reference | `<reference #4>` |
| heap | `<heap: #3 array(8), #4 ref 10>`: the length of each array and the content of each reference |

Printing is pure, so the elements of mutable arrays are not printed; `freeze` them to see them.
`eqCheck`, which the test suite uses to compare values, compares immutable arrays by their elements.


Differences from the earlier implementation
-------------------------------------------

| Earlier (`rebase-master`) | Here |
| --- | --- |
| `RevM a`, a primitive type for `rev H -o rev (a, H)` | `MemR a`, declared by `effect MemR via MemBij` |
| `pureRevM`, `bindRevM`, `pinM`, `invertM` | `pureR`, `bindR`, `pinE`, `invertE` of the generated instances |
| `liftM : (a -> M b) -> (b -> M a) -> rev a -o RevM b`, `unliftM` | `liftE` and `unliftE` with `MemBij` |
| `M a`, `pureM`, `bindM` | `Mem a`, an instance of `Monad` |
| `runRevM` | none: `unliftE`, `fwdMem` and `runMem` |
| `caseM` | none: a case built from `pin` and `pinE` |
| `freezeMArray`, `deleteMArray`, `readIArray`, `checkLengthM` / `checkLengthI` | `freeze`, `freeMArray`, `readIArrayAt`, `checkLengthMArray` / `checkLengthIArray` |
| `modifyMArray`, `swapMArray`, `readMArray`, `writeMArray` (examples) | `modifyMArrayAt`, `swapMArrayAt`, `readMArrayAt`, `writeMArrayAt` |
| `slice2`, `combine2` | not ported |
| no references | `Ref`, `RefHole` and their operations |


Implementation
--------------

| Part | Files | Contents |
| --- | --- | --- |
| Module | `sparcl_stdlib/Base/Memory.sparcl` | the declarations, instances and the operations defined in Sparcl |
| Primitives | `MemoryImpl.hs` | the external values of `Base.Memory`; the operations on the heap are values of `MemBij` (`memBij`) |
| Values | `Value.hs` | `VHSt`, `VMArray`, `VIArray`, `VRef`; `HeapState` and its operations; printing; `eqCheck` |
| Tables | `Module.hs` | `memoryValues` and `memoryTypes` in `primitiveValues` and `primitiveTypes` |
| Package | `sparcl.cabal` | the dependency `vector` |
