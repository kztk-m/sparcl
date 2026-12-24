The Standard Module `Base`
==========================

Author: Claude (Anthropic)

This note describes the standard module `Base` and the declarations of values and types implemented by the processor (branch `rev-extension`).


Where `Base` is
---------------

`Base` is the ordinary Sparcl file `sparcl_stdlib/Base.sparcl`.
The directory `sparcl_stdlib` holds the standard modules; it is the data directory of the package (`data-dir` and `data-files` in `sparcl.cabal`), so it is installed with the executable.

The loader takes the directory of the standard modules as an argument (`runLoader stdlib searchPath ...` in `Module.hs`):

* the REPL takes it by the option `--stdlib=DIR`, and otherwise uses the data directory of the package (`getDataDir` of `Paths_sparcl`); `cabal run` points that directory at the source tree;
* the tests and the benchmark pass `./sparcl_stdlib`, since they run from the root of the repository.

A module is looked up in the directory of the standard modules first, and then on the search path.
A standard module that is also found on the search path is an error, so that a file such as `./Base.sparcl` cannot silently replace `Base`.


Implicit import
---------------

Every module other than `Base` imports `Base` implicitly, as Haskell's `Prelude`.
A module that imports `Base` explicitly does not get the implicit import, so an import list restricts the names of `Base` in scope:

```
import Base (Int, Bool, eqInt)

sig t : Bool
def t = eqInt 1 2
```

Here `+` is not in scope (`Examples/ImportBaseList.sparcl`, `Nonexamples_Illtyped/ImportBaseList.sparcl`).
As for other modules, instances and class methods are available regardless of the import list.


External declarations
---------------------

Values and types implemented by the processor are declared with the reserved word `external`:

```
external data Int
external sig (+) : Int -o Int -o Int
fixity + 60 left
```

* `external sig x : t` declares a value `x` of type `t`, with no definition.
* `external data T a1 ... an` declares a type `T` with no constructors; its kind comes from its binders, as for `data`.
* They can appear only at the top level; fixity declarations apply to external operators as to others.

The loader matches the external declarations of a module with the processor's tables (`primitiveValues` and `primitiveTypes` in `Module.hs`) by fully qualified name:

1. an external declaration without an entry in the tables is an error (`No built-in implementation of the external value: ...`, `No built-in external type: ...`);
2. every entry of the tables belonging to a module must be declared in that module (`Module M must declare as external: ...`).

So `external` can be used only in the standard modules, without a check of its own: the entries of the tables are all in `Base` and `Base.Memory` (rule 1), and a user module of either name is rejected as a clash (see above).
The error cases are `Nonexamples_Illtyped/ExternalValue.sparcl` and `Nonexamples_Illtyped/ExternalType.sparcl`.

The type checker refers to some names of `Base` by their fully qualified names (`Base.Bool`, `Base.True`, `Base.Int`, `Base.EffectR`, ...), defined in `Name.hs`.
The type constructor `rev`, tuples and function types are built in, not declared in `Base`.


Contents of `Base`
------------------

* the types `Int`, `Char`, `Rational` (external), `Bool`, `Un` and `Many`;
* the arithmetic operators on `Int` and `Rational` and their fixities, and the comparisons `eqInt`, `leInt`, `ltInt` and the same for `Char` and `Rational` (external);
* the classes `Functor` (`fmap`), `Applicative` (`pure`, `<*>`) and `Monad` (`bind`), with unrestricted arrows, and the operators `<$>` and `>>=` for `fmap` and `bind` (`Examples/ClassMonad.sparcl`); `Base` has no instances of them;
* the class `EffectR` of effects over `rev`, used by `rev*` patterns, its subclasses `InvertibleEffectR` and `PinnableEffectR`, and their instances for `rev` (see `notes/RevStar.md`);
* the subclass `LiftableEffectR m (out arr)` of `EffectR`, which relates an effect to the arrow implementing it (see `notes/Effect.md`); `Base` has no instance of it.

`invertE` of `InvertibleEffectR` replaces the function `invert` that several examples used to define for themselves:

```
sig delete : (a # p -> a # q -> Bool) -> a -> rev a -o rev ()
def delete eq c = invertE (\(rev ()) -> const eq c)
```


The standard module `Base.Internal`
-----------------------------------

`Base.Internal` is the file `sparcl_stdlib/Base/Internal.sparcl`.
Unlike `Base`, it is not imported implicitly: it declares the classes of arrows over the contents of `rev` from which an effect over `rev` is implemented, and only modules implementing effects need them.

```
data Bij a b = Bij (a -> b) (b -> a)

class InternalArrowR arr where
  sig internalArr : Bij a b -> arr a b
  sig internalComp : arr a b -> arr b c -> arr a c
  sig internalFirst : arr a b -> arr (a, x) (b, x)
end

class InternalInvertibleArrowR arr extends InternalArrowR arr where
  sig internalInvert : arr a b -> arr b a
end

class InternalPinnableArrowR arr extends InternalArrowR arr where
  sig internalPin : (s -> arr a b) -> arr (s, a) (s, b)
end
```

* `Bij f g` pairs a function `f` and its inverse `g`; that they are inverse is not checked, as for `lift`.
  This is the only unchecked step besides the instances themselves: the methods make arrows from such pairs, and are correct when the pairs and the instances are.
* `internalArr` makes an arrow from a `Bij`.
* `internalComp` composes arrows, and `internalFirst` applies an arrow to the first component of a pair.
* `internalInvert` inverts an arrow; `internalPin` chooses the arrow applied to the second component by the value of the first, as `pin` does.

`Base.Internal` has instances of the three classes for `Bij` itself, where `internalArr` is the identity; `Examples/EffectArrowBij.sparcl` evaluates some of their arrows.
An effect declaration makes an effect over `rev` from instances of these classes; see `notes/Effect.md`.


The standard module `Base.Memory`
---------------------------------

`Base.Memory` is the file `sparcl_stdlib/Base/Memory.sparcl`, imported explicitly.
It provides the monad `Mem` over a hidden heap of mutable arrays and references, its reversible version `MemR`, and the operations on arrays and references; its external values are implemented in `MemoryImpl.hs`.
See `notes/Memory.md`.


Implementation
--------------

| Part | Files | Changes |
| --- | --- | --- |
| Syntax | `Surface/Parser/Id.hs`, `Surface/Parser/Exp.hs`, `Surface/Syntax.hs` | the reserved word `external`; a flag `Linkage` (`Ordinary` or `External`) on `DSig` and `DData` |
| Renaming | `Renaming.hs` | external signatures defined as names of the module, returned with the external types |
| Type checking | `Typing/Typing.hs`, `Typing/Type.hs` | the types of external values in scope for all definitions; the kind of `rev` computed from its name |
| Modules | `Module.hs` | the processor's tables and their matching (`checkExternals`); the directory of the standard modules (`lcStdlibDir`, `searchModule`); the implicit import (`readModule`) |
| REPL | `REPL.hs`, `app/Main.hs` | `Base` loaded through the loader; the option `--stdlib` |
