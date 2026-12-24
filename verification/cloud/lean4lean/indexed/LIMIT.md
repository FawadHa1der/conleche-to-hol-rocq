# A shared universe changes the collapse criterion

Consider a single indexed proposition, in the declarative language of
LeanPort. At each level u take

    T u = Π X : Sort u, X → X → X
    P u = λ X x y, x               Q u = λ X x y, y
    B u : T u → Prop
    L u : B u (P u)               R u : B u (Q u)

Write S(u) for definitional equality of P u and Q u at some type.
The [generic projection theorem](../dependent/collapse/GenericRank.v)
lets us use the expected type T u whenever this equation holds.
Use the full [dependent telescope](LimitTelescope.v) with one
universe parameter. The motive level v is an expression in u.

    M : Π i : T u, B u i → Sort (v u)
    x : M (P u) (L u)              y : M (Q u) (R u)
    F M x y : Π i t, M i t
    F M x y (P u) (L u) ≡ x
    F M x y (Q u) (R u) ≡ y

[LimitDependent.history](LimitDependent.v) checks a single
`VDInduct` from the empty environment for **every** well-scoped v.
The two constructor heads are different. Both computations have
the correct type before either is installed. The history judgment
requires much less than the executable admission procedure.

## Exact answer

Let f(n) be the numerical value of v with u set to n. Start at zero
and iterate f. [FibreSpectrum.least_closed](FibreSpectrum.v) proves

    S(k)  ⇔  k ≤ some iterate  ⇔  k ≤ b for every b with f(b) ≤ b.

For the last equivalence see [FibreLevel.orbit_exact](FibreLevel.v).
This gives an effective test with no open-ended iteration.

* If f(n) ≥ n+1 for every n, **every numerical rank passes**. This
  condition is decidable from positivity at zero and the eventual
  offset of v. It is equivalent to collapse on all legal judgments
  with zero universe parameters, including open term contexts.
* Otherwise the **exact last passing rank is f(f(0))**. The second
  step matters. For `max 1 (imax 4 u)` the orbit is 0, 1, 4, 4.
  [plateau_exact](FibreSpectrum.v) proves the cutoff is four.
* A symbolic query level equivalent to a numeral uses the same test.
  Every unbounded query fails. **Total collapse is impossible** in
  this family. This includes v = u+1. The independently quantified
  motive of the earlier [two-proof case](../next/SparseSpectrum.v)
  has a different answer.

The complete decision procedure is `succeeds`, with correctness
theorem `exact_test`. Example values below use numerical iteration
from zero. A constant zero is the executable's choice.

| v | Orbit start | Positive S(k) | S(free parameter) |
|---|---|---|---|
| 0 | 0, 0 | none | fails |
| u | 0, 0 | none | fails |
| imax (u+1) u | 0, 0 | none | fails |
| max 1 (imax 4 u) | 0, 1, 4, 4 | 1 through 4 | fails |
| u+1 | 0, 1, 2, 3 | all | fails |

When f(0) is positive, the environment types all the open
[arrow-labelled programs](LabelledProgram.v) and fails injectivity,
sorted product cancellation and weak-head preservation. This uses
the negative result on total collapse. It would be unsound to infer
injectivity merely because f(0) is zero. [Contrasts.v](Contrasts.v)
gives a warning from a different family.

## Why both bounds hold

**Lower bound.** Given S(u), convert the constructor result indices.
Proof irrelevance then identifies L and R. Open both closed equations
at three fresh variables and substitute the constant motive with value
X and two arbitrary x,y : X. Congruence of the recursor now gives
x ≡ y. [LimitRaised.transfer](LimitRaised.v) proves S(u) implies
S(v[u]) including symbolic substitutions. Downward closure fills
all skipped numerical ranks. The proof needs no injectivity.

**Upper bound.** A fixed branch selector can give a value in the
wrong fibre. Instead [FibrePick.v](FibrePick.v) uses finite observations
of the index to choose branch tokens, closes upwards and restricts to
tokens in the actual result fibre. This operation is continuous and
inhabits that fibre in the graph model even on inputs with neither
observation. [FibreRec.v](FibreRec.v) builds a graph for all five
arguments. [FibreSound.v](FibreSound.v) validates the constants and
both closed iota rules. At every level instance it suffices that the
index sort supplies a distinguishing token or the target is thin
(all inhabitants of any common type agree).

For each b with f(b) ≤ b, the [cut model](FibreBound.v) has thin
targets when the index rank is at most b. Above b the index supplies
the distinguishing token. This refutes every test above b.
The [eventual model](../next/Eventual.v) sends every fixed level to
the bottom and distinguishes growing levels. Because the motive
shares the **only** parameter of the index, substitution of a fixed
level leaves the motive fixed. Thus the eventual model works even
when no numerical cut exists. It refutes S(u) for a fresh u.

## What reaches the executable

[LimitGate.v](LimitGate.v) checks the actual family and constructors
on the empty prefix. Below fuel two generation declines. From two on,
generation returns the small recursor, and submitting it succeeds.
For any fuel and any submitted list, every success returns that same
block. [LimitProject.v](LimitProject.v) reads its signatures and both
rule bodies and reconstructs the two equations.
[FibreGate.accepted](FibreGate.v) gives the history, injectivity and
exact spectrum of that result.

Changing just the motive level to u+1 throughout the telescope and
branch annotations gives [raised_only](FibreGate.v). The same
projection reads it. The executable rejects it from fuel two and
declines below two. The numerical collapse and universal typing
results apply to this **counterfactual declarative history**.
There is no claim that Lean accepts it or that arbitrary LeanPort
admissions are safe.

## A second realization and a strict ordering

[LimitDecl.v](LimitDecl.v) uses the same B, L, R with a shorter
observer of type Π i : T u, B u i → T(u+1). It returns the corresponding
higher selector on each constructor. [LimitErase.v](LimitErase.v)
translates it into [the earlier promotion theory](../next/PROMOTE.md)
by forgetting the proof argument. [LimitSpectrum.v](LimitSpectrum.v)
proves the exact numerical limit here too. The executable rejects
this shortened observer, which has a different signature and order
of arguments from the dependent recursor.

[LimitOrder.all_histories and history_order](LimitOrder.v) use this
shortened observer at the numerical stage to realize the whole
[displayed chain](README.md) by declarative histories. The proof
establishes inclusion in the earlier promotion theory. Equality of
the constant-free theories of the different limit constructions
remains open. Matching selector spectra alone cannot prove it.

## Independent finite checks

[orbit.mjs](orbit.mjs) directly evaluates 722,366 ordered expression
trees of up to 11 nodes through input 16. It finds 229,986 fixed at
zero, 122,430 reaching a positive fixed point in one step, 315 needing
two and 369,635 classified as unbounded. Its first two-step example
is `max 1 (imax 2 u)`. Of 462 monotone functions on six ranks,
44 needed more than two steps. The syntax of level expressions is
material to the short bound.

Among 12,090 unordered pairs of the 155 distinct sampled tables,
432 reached the cap together while neither did alone. For example
one rule can supply 1 and another can supply `imax (u+1) u`.
These counts concern finite abstractions. The single-recursor
theorem does not establish a correspondence for a combined block.

[The subsequent composition proof](COMPOSITION.md) realizes this
pair and decides every finite list within the same declaration.
[The executable](MACHINE.md) rejects the pair.
