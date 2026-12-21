The `do` and `doR` Notations
============================

Author: Claude (Anthropic)

This note describes the notations `do`, for the class `Monad` of `Base`, and `doR`, for the class `EffectR` of effects over `rev` (branch `rev-extension`).
Both are sugar for chains of `bind` and `bindR`, as Haskell's `do` is for `>>=`.
The examples are `Examples/DoNotation.sparcl` and `Examples/DoModB.sparcl`, which are evaluated by the test suite.


Syntax
------

    exp  ::= ... | do stmt; ...; stmt [;] in exp | doR stmt; ...; stmt [;] in exp
    stmt ::= pat <- exp | exp

* `do` and `doR` are reserved words.
* The statements are separated by `;`, and the last one may be followed by `;`.
* The expression after `in` is the result, and extends as far as possible, as the body of `let`.
* There may be no statements: `do in e` is `e`.
* A statement is a binding `p <- e` if it starts with a pattern followed by `<-`, and otherwise an expression.
* There are no `let` statements; a `let` can be written in the result or in a statement.

```
sig twoSteps : Int -> Maybe (Int, Int)
def twoSteps n = do x <- safeDiv n 2; y <- safeDiv x 3 in pure (x, y)

sig incPair : rev (Int, Int) -o RB (Int, Int)
def incPair p =
  doR rev* (x, y) <- pureR p;
      x <- addRB 1 x;
      y <- addRB 2 y
  in pureR (rev (y, x))
```


Meaning
-------

| Notation | Expansion |
| --- | --- |
| `do p <- e; ss in e0` | `bind e (\p -> do ss in e0)` |
| `do e; ss in e0` | `bind e (\_ -> do ss in e0)` |
| `doR p <- e; ss in e0` | `bindR e (\p -> doR ss in e0)` |
| `doR e; ss in e0` | `bindR e (\(rev* ()) -> doR ss in e0)` |
| `do in e0`, `doR in e0` | `e0` |

* In `do`, the continuation of `bind` is unrestricted, so a pattern that does not match fails at run time, as in a lambda.
* In `doR`, the continuation of `bindR` is linear and takes a `rev` value: a variable bound by a statement is an invertible variable, used exactly once, and a pattern is a variable or a `rev*` pattern.
* A `rev` value cannot be dropped, so a statement `e` of `doR` must have type `m ()` (`Nonexamples_Illtyped/DoRNotUnit.sparcl`); a bound variable that is not used is an error as for other linear variables (`Nonexamples_Illtyped/DoRUnused.sparcl`).

The two notations are told apart by their keywords, not by types, since they are expanded before type checking.

`bind` and `bindR` are those of `Base`, whatever is in scope: the expansion refers to them by their full names, so a local definition named `bind` does not change it, and `Base` need not be imported with them (`Examples/DoModB.sparcl`).
For this, a module keeps the types of class methods, as it keeps their values, regardless of import and export lists; their names stay out of scope.

`do` and `doR` are unrelated to `revdo`, a notation for chains of `pin` (see `notes/Syntax.md`).


Implementation
--------------

| Part | Files | Changes |
| --- | --- | --- |
| Syntax | `Surface/Parser/Id.hs`, `Surface/Parser/Exp.hs`, `Surface/Syntax.hs` | the reserved words `do` and `doR`; the expression `Do`, which exists only before renaming (its tag `XDo` is `Void` after) |
| Renaming | `Renaming.hs`, `Name.hs` | the expansion (`expandDo`), with `bind` and `bindR` referred to as built-in names (`nameBind`, `nameBindR`) |
| Modules | `Module.hs` | the types of class methods kept by import and export lists (`restrictNames`) |

Type checking, desugaring and evaluation see only the expansion.
Type errors are reported on it, as applications of `Base.bind` or `Base.bindR`, at the locations of the statements.
