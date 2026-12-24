Effect Declarations in Sparcl
=============================

Author: Claude (Anthropic)

This note describes effect declarations (branch `rev-extension`).
An effect declaration introduces a new effect over `rev`: a type constructor `R` together with instances of the class `EffectR` of `Base`, of its subclass `LiftableEffectR` and, when possible, of its subclasses `InvertibleEffectR` and `PinnableEffectR` (see `notes/RevStar.md`).
The instances are implemented by an arrow over the contents of `rev`, an instance of the classes of the standard module `Base.Internal` (see `notes/Stdlib.md`).
Through `LiftableEffectR`, a computation of the effect is turned into such an arrow, and so is run.
The examples are taken from `Examples/EffectDecl.sparcl` and `Examples/EffectInstances.sparcl`, which are type-checked by the test suite, and from `Examples/EffectRun.sparcl` and `Examples/EffectLift.sparcl`, which are also evaluated.


Overview
--------

An arrow is implemented by instances of the classes of `Base.Internal`.
`Base.Internal` itself implements them by pairs of a function and its inverse (forward and backward), the type `Bij` (see `notes/Stdlib.md`):

```
import Base.Internal

data Bij a b = Bij (a -> b) (b -> a)    -- in Base.Internal

instance InternalArrowR Bij where      -- in Base.Internal
    def internalArr b = b
    def internalComp (Bij f g) (Bij h k) = Bij (\x -> h (f x)) (\z -> g (k z))
    def internalFirst (Bij f g) = Bij (\(a, x) -> (f a, x)) (\(b, x) -> (g b, x))
end
```

The declaration

```
effect RB via Bij
```

introduces the type constructor `RB : Type -> Type` and an instance of `EffectR RB`, so that `rev*` patterns and the methods of `EffectR` can be used at `RB`:

```
sig swapRB : rev (a, b) -o RB (b, a)
def swapRB (rev* (x, y)) = pureR (rev (y, x))
```

The declaration also introduces an instance of `LiftableEffectR RB Bij`, whose method `unliftE` turns a function of type `rev a -o RB b` into an arrow of type `Bij a b`, which runs it in both directions:

```
sig fwdB : Bij a b -> a -> b
def fwdB (Bij f _) = f

def t = fwdB (unliftE swapRB) (1, True)    -- (True, 1)
```

Since `Base.Internal` also has instances of `InternalInvertibleArrowR Bij` and `InternalPinnableArrowR Bij`, the declaration also introduces instances of `InvertibleEffectR RB` and `PinnableEffectR RB` (`Examples/EffectRun.sparcl`).
A module can implement the arrow classes for a type of its own in the same way (`MyBij` in `Examples/EffectInstances.sparcl`).


Syntax
------

    topdecl ::= ... | effect {{C1}} -> ... -> {{Cm}} -> R x1 ... xn via T [using e1, ..., ek]

* `effect`, `via` and `using` are reserved words.
* `R` is the name of the new type constructor, and `x1`, ..., `xn` are its parameters, written as the parameters of a `data` declaration (`x` or `(x : k)`).
* The hypotheses `{{C1}}`, ..., `{{Cm}}` are classes, as in the head of an instance declaration; they may refer to the parameters.
* `T` is a type at the level of applications, which may refer only to the parameters.
* The expressions `e1`, ..., `ek` after `using`, separated by commas, are usually names of instances of the arrow classes.

For example, `Examples/EffectDecl.sparcl` declares:

```
effect RB via MyBij
effect RB2 via MyBij using bijArr
effect RS s via StBij s
effect {{Eq s}} -> RE s via StBij s
```


Kinds
-----

`R` takes its parameters, then the result type: `R : k1 -> ... -> kn -> Type -> Type`, where `ki` is the kind of `xi`.
`T` must have kind `Type -> Type -> Type`: it is the type of arrows, from the type of the input to the type of the output.
So `RS s Int` is the type of the computations of the effect `RS s` returning an `Int`, and `RS s` itself can be passed where a type of kind `Type -> Type` is expected.

`R` has no constructors.
Its values are made and taken apart only by the methods of the generated instances (and by `rev*` patterns), and its representation is hidden.
`R` is exported and imported as other type constructors are, and the generated instances are found from other modules as other instances are.


Generated instances
-------------------

For the effect `R x1 ... xn` implemented by `T`, the declaration generates the instances

| Instance | Implemented by an instance of |
| --- | --- |
| `EffectR (R x1 ... xn)` | `InternalArrowR T` |
| `LiftableEffectR (R x1 ... xn) T` | `InternalArrowR T` |
| `InvertibleEffectR (R x1 ... xn)` | `InternalInvertibleArrowR T` |
| `PinnableEffectR (R x1 ... xn)` | `InternalPinnableArrowR T` |

each of type `forall x1 ... xn. {{C1}} -> ... -> {{Cm}} -> I` for its instance `I` in the table.
The generated instances have no names; they are used through instance search, as omitted instance arguments are (see `notes/TypeClasses.md`).

The instances of the arrow classes are chosen as follows, with the parameters fixed and the hypotheses available as instances:

* Each expression after `using` is type-checked, with its omitted instance arguments inserted and solved; its type must be an instance of one of the three arrow classes for `T`, and no class may be given twice.
* The instance of `InternalArrowR T` is the one given after `using`; otherwise the superclass field of a given instance of a subclass (`InternalInvertibleArrowR T` or `InternalPinnableArrowR T`); otherwise the one found by instance search, which must exist.
* The instances of the subclasses are the ones given after `using`, otherwise the ones found by instance search.
  When none is found, the corresponding instance of `InvertibleEffectR` or `PinnableEffectR` is not generated, and using `invertE` or `pinE` at `R` is an error where it is used.
  When several are found, the declaration is an error.

So `using` is needed only when the search would be ambiguous or would find an unwanted instance.
In `Examples/EffectInstances.sparcl`, `effect {{Eq s}} -> RC s via Checked s` uses its hypothesis `Eq s` to find the instance `{{Eq s}} -> InternalArrowR (Checked s)`.

An effect declaration needs the classes of `Base` and `Base.Internal`; a module declaring an effect imports `Base.Internal`, which it also needs to declare the instances of the arrow classes.


Running computations
--------------------

`Base` declares the class relating an effect to its arrow:

```
class LiftableEffectR m (out arr) extends EffectR m where
  sig liftE : arr a b -> rev a -o m b
  sig unliftE : (rev a -o m b) -> arr a b
end
```

`unliftE` turns a function into an arrow, which can be run as the arrow allows (forward and backward, for `Bij`).
`liftE` turns an arrow into a function.
At `m = rev`, they are `lift` and `unlift` with the pair of functions as an arrow.
As for `lift`, what is unchecked is that the arrow is made of functions inverse to each other; the fault lies where two functions are paired (by the constructor `Bij` of `Base.Internal`, or by the constructors of the arrow type), not in `liftE` or `internalArr`.
There is no function to run a computation of type `m a` itself, and no other means to take it apart: an effect is observed only as far as its arrow type is.
So a module can keep an effect abstract by not exporting the constructors of its arrow type, provided that its users do not import `Base.Internal`: instances are visible regardless of import and export lists, so `internalArr` of the instance of `InternalArrowR` for the arrow type makes an arrow from any `Bij`, which `liftE` makes a computation of the effect.

The parameter `arr` is an *output parameter* (see `notes/TypeClasses.md`): it is determined by `m`.
Instance search matches a goal `LiftableEffectR m arr` by `m` only, and unifies `arr` with the arrow of the instance found; so `unliftE f` has the type of the arrow of the effect of `f` without an annotation.
For this, the instances of the class are restricted:

* the type variables of the arrow of an instance head must occur in its effect;
* two instances whose effects match a common type are an error, even if their arrows differ.

The instances generated by effect declarations satisfy both, since `T` refers only to the parameters of `R` and `R` is new.
Instances can also be declared, for effects written in Sparcl.
`Examples/EffectLift.sparcl` declares the instance for `rev` with the arrow `Bij`, which `Base` does not have since `Bij` is in `Base.Internal`:

```
instance LiftableEffectR rev Bij where
    def liftE (Bij f g) = lift f g
    def unliftE h = let (f, g) <- unlift h in Bij f g
end
```


Meaning
-------

A computation of type `R x1 ... xn a` is represented by an arrow of type `T Resources a`.
`Resources` are the values of the invertible variables free in the computation, indexed by their addresses, as the evaluator uses them in the forward and backward evaluations of `rev` values.
It is not a type of Sparcl, and an arrow passes it to the functions of the `Bij` given to `internalArr` without looking at it, since the methods of the arrow classes are polymorphic.

The methods are built from the methods of the arrow classes as follows, where `x`, `y`, ... are fresh invertible variables:

* `pureR e`: `internalArr` of the forward and backward evaluations of `e`, from the resources to the value and back.
* `bindR m k`: the resources are split between `m` and `k`, `internalFirst` applies `m` to its part, the result is bound to `x` in the other part, and `k x` is applied to it.
* `unpairE e k`: forward, `e` is evaluated and its components bound to `x` and `y` in the resources, then `k x y` is applied; backward, the values of `x` and `y` are evaluated backward through `e`.
* `ununitE e m`: as `unpairE`, with no variables to bind; forward, `e` is checked to evaluate to `()`.
* `invertE f e`: `f x` has no free invertible variables but `x`, since `f` is unrestricted; it is made an arrow of type `T a b`, inverted with `internalInvert`, and applied to `e`.
* `pinE e h`: the resources are split between `e` and `h`, and `internalPin` applies `h v` to the second part for the value `v` of `e`, as `pin` does.
* `liftE t e`: `internalArr` of the forward and backward evaluations of `e`, followed by `t`.
* `unliftE f`: as in `invertE`, `f x` is made an arrow of type `T a b`, which is closed: its resources hold `x` only.

The resources are split as the evaluator does for the arguments of a constructor in a `rev` value: forward, both parts get all the resources and each reads only its own variables; backward, the resources of the two parts are joined, which are disjoint by linearity.
So the functions of the `Bij` given to `internalArr` are not inverse on whole resources: forward they read a part of the resources they are given, and backward they give back that part only.
An arrow cannot observe this, since it does not look at the resources, and the computations are closed where values enter or leave them (`invertE`, `unliftE`).

The methods are implemented in Haskell (`EffectImpl.hs`), as functions of the dictionaries of the arrow classes.


Errors
------

| Situation | Message |
| --- | --- |
| `Base.Internal` not loaded | `An effect declaration needs the class Base.Internal.InternalArrowR, which is not loaded; import its module.` |
| a hypothesis that is not a class | `Not a class: ...` |
| a type after `via` of a wrong kind | `Kinds do not match: ...` |
| a type after `via` with a variable that is not a parameter | `Unbound type variable: ...` |
| an expression after `using` that is not an instance of an arrow class | `An expression after using must be an instance of one of the classes ...` |
| an instance after `using` for another type than `T` | `Types do not match: ...` |
| two expressions after `using` for the same class | `Two expressions after using are instances of ...` |
| no instance of `InternalArrowR T` | `No instance found for Base.Internal.InternalArrowR ...` |
| several instances of an arrow class, none given after `using` | `Several instances match ...` |
| `invertE` or `pinE` at an effect without the instance | `No instance found for InvertibleEffectR ...` (where it is used) |
| an instance of `LiftableEffectR` whose arrow has a variable not in its effect | `Type variable ... of an output parameter of the instance head ... does not occur in its other arguments, ...` |
| two instances of `LiftableEffectR` for matching effects (declared, or declared and generated) | `Instances for a class with output parameters overlap at ...` |
| `unliftE` or `liftE` where the effect is not determined | `Ambiguous instance argument: ...` |

The errors of the declaration are reported in the context `when checking the effect declaration of R`.
The error cases are in `Nonexamples_Illtyped/Effect*.sparcl`.


Implementation
--------------

| Part | Files | Changes |
| --- | --- | --- |
| Syntax | `Surface/Parser/Id.hs`, `Surface/Parser/Exp.hs`, `Surface/Syntax.hs` | the reserved words `effect`, `via`, `using`; the declaration `DEffect` |
| Renaming | `Renaming.hs` | the parameters scope over the hypotheses and the type after `via`; the expressions after `using` renamed as expressions |
| Kinds | `Typing/Typing.hs` | the kinds of `R` and of the type after `via`, inferred with the data types, synonyms and classes |
| Type checking | `Typing/Typing.hs`, `Typing/TCMonad.hs` | the choice of the arrow instances and the types of the generated instances (`checkEffectDecls`, `TypedEffectInstance`), registered with the declared instances before the definitions are checked |
| Output parameters | `Surface/Parser/Exp.hs`, `Surface/Syntax.hs`, `Renaming.hs`, `Typing/TCMonad.hs`, `Typing/Instance.hs`, `Typing/Typing.hs` | the parameters `(out x)` of class declarations (`ParamMode`, `ciOutParams`), search by the other arguments and unification of the output ones (`splitClassArgs`, `searchTy`), solving repeated while it determines more types (`solveInstGoals`), the checks of instance heads and overlaps (`checkOutParamVars`, `checkOverlaps`) |
| Desugaring | `Desugar.hs`, `Name.hs` | each generated instance is a function of its instance arguments returning a dictionary whose methods are the Haskell functions applied to the dictionary of the arrow class (`desugarEffectInstance`; the names `effectInstName`, `effectHookName`) |
| Evaluation | `EffectImpl.hs`, `Value.hs`, `Module.hs` | the methods (`effectHooks`), the resources as a value (`VResources`), and the methods among the processor's values |


Limitations
-----------

* That the functions of a `Bij` are inverse, and the laws of arrows, are not checked.
* The generated instances cannot be passed explicitly, since they have no names.
