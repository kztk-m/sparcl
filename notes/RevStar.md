`rev*` Patterns in Sparcl
========================

Author: Claude (Anthropic)

This note describes `rev*` patterns (branch `rev-extension`): pattern bindings that take apart a value of type `rev t`, like `rev` patterns, but whose body is a computation of type `m r` for an effect `m` over `rev`, instead of a `rev` value.
The effect is given by an instance of the class `EffectR` of the standard module `Base` (see `notes/Stdlib.md`), which the type checker finds by instance search, as for an omitted instance argument (see `notes/TypeClasses.md`).
The examples are taken from `Examples/RevStar*.sparcl`, which are type-checked and evaluated by the test suite.


Overview
--------

`Base` declares the class and its instance for `rev`:

```
class EffectR m where
  sig pureR : rev a -o m a
  sig bindR : m a -o (rev a -o m b) -o m b
  sig unpairE : rev (a, b) -o (rev a -o rev b -o m c) -o m c
  sig ununitE : rev () -o m r -o m r
end

instance EffectR rev where
  def pureR x = x
  def bindR x k = k x
  def unpairE p k = case p of rev (a, b) -> k a b end
  def ununitE u m = case u of rev () -> m end
end
```

A program uses it as follows:

```
sig swapM : {{EffectR m}} -> rev (a, b) -o m (b, a)
def swapM (rev* (x, y)) = pureR (rev (y, x))
```

In `swapM`, the pattern `rev* (x, y)` binds `x : rev a` and `y : rev b`, and the body has type `m (b, a)` for the effect `m` of the instance argument.
With `m = rev`, `swapM` is an invertible function; with a reversible state (`RState` in `Examples/RevStar.sparcl`), the same pattern threads a state through the body.


The class `EffectR`
-------------------

`pureR` and `bindR` are the operations of a monad relative to `rev`.
`unpairE` and `ununitE` take apart a `rev` pair and a `rev ()` in a computation of `m`; they cannot be defined from `pureR` and `bindR`, and `rev*` patterns are translated with them.

A `rev*` pattern always uses `Base.EffectR`, found by its fully qualified name, whatever the import lists say.
Neither the class nor its methods need to be in scope: `Examples/RevStarModB.sparcl` imports `Base (Int)` only.
Instances declared in other modules are found as other instances are (`RReader` of `Examples/RevStarModA.sparcl`).

`Base` also declares two subclasses, which `rev*` patterns do not use:

```
class InvertibleEffectR m extends EffectR m where
  sig invertE : (rev a -o m b) -> rev b -o m a
end

class PinnableEffectR m extends EffectR m where
  sig pinE : rev a -o (a -> m b) -o m (a, b)
end
```

For `m = rev`, `invertE` inverts an invertible function and `pinE` is `pin`; `Base` declares these instances.
A third subclass, `LiftableEffectR`, relates an effect to the arrow implementing it (see `notes/Effect.md`).


Syntax
------

    pat ::= ... | rev* pat

* `rev*` is one token, written without a space.
* A `rev*` pattern can appear wherever a `rev` pattern can: in lambda abstractions, in the clauses of definitions, in `case` alternatives and in `let`.
* It may appear under constructor patterns (as in `Tagged True (rev* (a, b))`), but not under `rev` or `rev*` patterns.
* It cannot be bound by `revdo`.
* A clause with a `rev*` pattern cannot have a `with`-clause.


Typing
------

For each lambda abstraction, `let`, `case` alternative or definition clause that has `rev*` patterns, the type checker makes one instance goal `EffectR m` for a fresh `m`, shared by all its `rev*` patterns and solved like an omitted instance argument.
Roughly, the binding is typed as if annotated with `{{EffectR m}} -> rev t -o m r`:

* `rev* p` has type `rev t` when `p` has type `t`;
* each variable `x : s` of `p` is bound with type `rev s`, and is linear;
* the body has type `m r`.

The effect `m` is determined by the context; for example, by the signature of a definition (`swapR : rev (a, b) -o rev (b, a)` gives `m = rev`), or by the signature's own instance argument (`{{EffectR m}}` in `swapM`).
A definition without a signature does not generalize over instance arguments, so `m` must be determined inside it.

A binding with both `rev` and `rev*` patterns is typed as a binding with `rev` patterns, whose body must have a `rev` type; so its `m` is `rev`.

Clauses are grouped as for `rev` patterns: consecutive clauses (or alternatives) whose patterns are equal once the `rev` and `rev*` subpatterns are removed form a group, and a `rev` case chooses among the clauses of a group.
Since an `EffectR` has no reversible branching, a clause with a `rev*` pattern must be the only clause of its group.
The clauses of `pick` below are allowed, because they are told apart by the first argument, not by the reversible ones:

```
sig pick : Bool -> rev (a, a) -o rev a -o rev (a, (a, a))
def pick True  (rev* (a, b)) (rev c) = rev (a, rev (b, c))
       | False (rev* (a, b)) (rev c) = rev (c, rev (a, b))
```


Meaning
-------

A `rev*` pattern is translated with the existing single-branch `rev` case and the methods `unpairE` and `ununitE` of the instance argument `d`.
For `rev* p` matched against `x`, where `p` has the variables `y1`, ..., `yn` from left to right:

* if `p` is a variable `y`, the body is evaluated with `y = x`;
* if `n = 0`, the result is `ununitE d (case x of rev p -> rev () end) body`;
* if `n = 1`, the result is `(\y1 -> body) (case x of rev p -> y1 end)`;
* if `n >= 2`, the result is `unpairE d (case x of rev p -> rev (y1, rev (y2, ...)) end) (\y1 r1 -> unpairE d r1 (\y2 r2 -> ... (\yn-1 yn -> body)))`.

When a clause has several `rev*` patterns, they are translated from left to right, the leftmost outermost.
When it also has `rev` patterns, these are matched first by a `rev` case with one branch, inside which the `rev*` patterns are translated.

For example, with `m = rev`, `fwd swapM (1, 2)` and `bwd swapM (1, 2)` both give `(2, 1)` (`fwd` and `bwd` run an invertible function forward and backward, as defined in `Examples/RevStar.sparcl`); with the state, `sum3` in `Examples/RevStar.sparcl` adds three numbers to the state, returning the old states, and runs backward as well.


Errors
------

| Situation | Message |
| --- | --- |
| a clause with `rev*` patterns that is not alone in its group | `A clause with rev* patterns must be the only clause with its non-rev part, ...` |
| a `rev*` pattern in a `rev` or `rev*` pattern | `rev* patterns cannot be nested in rev or rev* patterns.` |
| a `rev*` pattern in `revdo` | `rev* patterns cannot be used here.` |
| a clause with `rev*` patterns and a `with`-clause | ``A clause with rev* patterns cannot have a `with'-clause.`` |
| `m` not determined | the error of an undetermined instance argument |
| `Base` not loaded (for example, at the REPL when loading it failed) | `A rev* pattern needs the class Base.EffectR, which is not loaded.` |

The error cases are in `Nonexamples_Illtyped/RevStar*.sparcl`.


Implementation
--------------

| Part | Files | Changes |
| --- | --- | --- |
| Syntax | `Surface/Parser/Id.hs`, `Surface/Parser/Exp.hs`, `Surface/Syntax.hs` | the token `rev*`; the pattern `PREVStar`, which after type checking carries the hole of its instance argument |
| Renaming | `Renaming.hs` | `rev*` patterns renamed like `rev` patterns; the `with`-clause check |
| Pattern separation | `Surface/PatSeparation.hs` | the separation of a pattern into its non-rev part and its `rev` / `rev*` subpatterns, and the grouping of clauses, shared by the type checker and the desugarer |
| Type checking | `Typing/Typing.hs`, `Typing/TCMonad.hs` | one instance goal of `Base.EffectR` per binding (`withRevStarGoal`); the body in `m`; the group rule (`checkRevStarGroups`) |
| Desugaring | `Desugar.hs` | the translation above (`makeRevStarCase`, `revStarBind`), with the methods named by `nameUnpairE` / `nameUnunitE` (`Name.hs`) |
| Modules | `Module.hs` | class methods kept in value tables regardless of import lists |


Limitations
-----------

* A program writes the instances of its effects itself, or declares an effect with an effect declaration, which generates them (see `notes/Effect.md`).
* There are no operations to move between `rev` and other effects beyond what a program defines itself.
