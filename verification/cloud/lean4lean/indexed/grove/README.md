# When two checked definitions separate reduction policies

[Proof replay](../REPLAY.md) · [Selector and program consequences](../canopy/README.md) · [Earlier Church triples](../chord/README.md)

**The minimum is 34 outer-body nodes.** Even after allowing every
binary association of the numeral operators and all natural numerals,
including zero and one, the only minimum is `(((N₂ N₃) N₄) f) I`.
It takes 262,146 rounds. Admission and checking the fixed query need
fuel 2. Eager evaluation needs depth 17. No fuel suffices under the
normal policy, which allows 100,000 rounds.

## Exactly what is minimized

Use the common bottom proposition at every leaf. Write `b = ⊥ → ⊥`,
`I = λx : ⊥, x`, and `op = b → b`. Install the two independent
definitions `D x y = y` and `C f = X I`. Check `C (D I) : b`.
[Forest](Forest.v) specifies the outer body grammar.

```text
Q ::= Nᵣ | Q Q        r ≥ 0
X ::= f  | Q X
```

A numeral means `λg.λx.gʳ x`. At position n the argument type of g
is level n, starting at b and replacing each level by its endomorphism
type. A join raises the left subterm by one level. The base body `f I`
has four syntax nodes. Each numeral contributes `2r + 4` including its
application. [Admit.linear](Admit.v) relates this count to
`DoubleRun.size`. It excludes annotation sizes, the outer binder, D
and the query. The minimum is specific to this grammar and size measure.

## Arithmetic and the actual evaluator

A join `l r` has value `value(r)^value(l)`. The number w of D calls is
one for f and is multiplied by each Q along X. In particular 0⁰ = 1.
[Measure](Measure.v) interprets an operator at each higher order as a
function on the previous space. [Logical](Logical.v) proves that a
numeral batch preserves a relation on arbitrary pending arguments.
This lets a single proof handle both local work and depth.

[Erase](Erase.v) distinguishes reaching D after h batches from
delivering the tail silently after h batches. A ground zero erases its
input at cost one. Positive r adds one batch to the first descent for
an active argument. For a silent argument it spends `1 + r h` batches.
Higher orders iterate the transformer and add the outer batch.

[Eval.evaluate and Eval.method](Eval.v) hold for every input, even
with an arbitrary raw payload in place of I. Required rounds are
`w + 2`. Required depth d is `h + 3` when active and `h + 2` when
silent. Each insufficient budget yields `Decline OutOfFuel`.
Otherwise both methods return the emitted I. [Later](Later.v) proves
these costs persist after any successful ordinary declaration batch.
The old names still resolve. Semantic claims about the enlarged history
require certification separately.

[Active.exact](Active.v) removes the positive-numeral restriction from
the simple first-descent formula whenever at least one call survives.
It can go wrong in both directions when w = 0.

* `N₀ (N₁ⁿ f)` needs depth 3. The simple estimate is n + 4.
* `Nₙ₊₂ (N₀ f)` needs depth n + 5. The estimate is 5.
  At n = 0 this also shows that accidental equality proves no liveness.

[Transaction.exact](Transaction.v) uses the environment returned by
`check_declarations` from empty, `check` on the fixed query, and
`whnf_method` at the same fuel. Success is equivalent to fitting the
round cap, paying the maximum of checking cost and d, and returning I.
[Safe.model](Safe.v) independently supplies a certified history with
zero-only selector spectrum. For an open payload in a bottom-tree
telescope, declarative equality of the call to I at b is equivalent
to source typing of the payload at b. This includes trees where
execution always exhausts the round cap.

## Exhaustive proof of minimality

[BoundEnum](BoundEnum.v) and [BoundUnique](BoundUnique.v) prove
coverage and absence of duplicates. [Bound](Bound.v) reflects exact
binary-natural arithmetic and computes the singleton window
`100000 < w + 2 ≤ 1000000` through size 34. [BoundCounts](BoundCounts.v)
certifies 30,995 bodies, 1,076 with only positive numerals and 185
with every numeral at least two. Exactly eight exceed the eager cap.
All eight are left triples.

```text
(3,3,2) (2,4,3) (3,3,3) (4,2,3)
(2,5,2) (3,4,2) (4,3,2) (5,2,2)
```

[Transaction.minimum and tiny](Transaction.v) transport the arithmetic
result to actual policy success. The size bound does not enter the
general evaluator or admission theorems.

## Separate costs and their attainable values

[Tower](Tower.v) proves that the alpha comparison spends the node count
on a painted level. The recurrence starts at 7 and doubles plus one
each time. Its 256-node allowance covers levels through 5.
[Admit](Admit.v) computes the maximum comparison level p and proves
that public checking costs `2 + e` with `e = max(0, p − 5)`.

[Peak.spectrum](Peak.v) classifies possible excess e at fixed size s
when each numeral is at least r. All three conditions are necessary
and sufficient.

* s is even.
* s = 4 or s ≥ 2r + 8.
* e = 0 or s ≥ (2r + 4)(e + 5) + 4.

For r = 2 a failure at checking fuel 2 first occurs at 52 nodes.
[Ceiling.fits](Ceiling.v) shows every such strict tree fitting either
round cap has p ≤ 4 and checks from 2.

For unrestricted numerals [Profile.interface](Profile.v) gives the
entire simultaneous spectrum before applying the round caps. Every d
at or above the corresponding entry occurs with those exact w and e.

| D calls w | Minimum d at e = 0 | Minimum d at e > 0 |
|---|---:|---:|
| 0 | 3 | 3 |
| 1 | 3 | 4 |
| ≥ 2 | 4 | 5 |

[Shallow](Shallow.v) supplies the lower bound. An expensive operand
which a zero numeral ignores can raise e without increasing w.

[Inline](Inline.v) and [Affine](Affine.v) compute the price after
expanding both definitions. Work at a variable cost per D is affine
with coefficient w. The inlined depth minus named depth is zero
exactly when w ≤ 1. For w ≥ 1 it lies between w − 1 and
`(w − 1)(d − 3)`. [Extremal](Extremal.v) attains both bounds for
d ≥ 4. Moving unit numerals across a doubling numeral can vary the
inlined price by any chosen amount at equal size, checking cost,
rounds, named depth and named results. This compares local depth
independently of any round cap.

## Independent experiment

Run `node indexed/grove/check.mjs` from `verification/cloud/lean4lean`.
The script generates literal application syntax and executes an explicit
operand stack. It cross-checks clipped arithmetic and a separate
higher-order BigInt interpretation. It reads no proof artifacts.
30,987 runs finished. Eight were stopped when they crossed the eager
limit. The winner measured 353,690 inlined fuel units. Among 17,791
silent examples the simple estimate was too high 16,436 times and too
low 1,026 times. At size 34, `(N₅ N₄) (N₀ f)` measured 1,368 against
an estimate of 10. The 12,128 active cases containing zero motivated
the general proof in Active. These experiment counts are distinct
from the certified inventory.

See [Canopy](../canopy/README.md) for the selector and admission
theorems in this directory. Both project gates remain closed.

```text
full_port_complete=false
proof_acceptance=false
```
