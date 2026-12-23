# Where selector equations stop

Two closed functions take a type in Sort n and two elements of that
type. One returns the first element, the other the second. Write
**S(n)** when LeanPort proves these functions definitionally equal
at some common type. The type witness is existential. The analogous
test with a level expression u and W free universe variables is
`equal_selectors E W u`.

There are two different answers to the collapse question.

* For the [two-constructor recursor](../dependent/Elimination.v)
  over the empty environment, **every finite cutoff occurs**. A motive
  of constant value n gives exactly S(0) through S(n). Total collapse
  occurs exactly when the motive level is unbounded.
* For an arbitrary finite well-formed environment, **all numerical
  equations together can still miss a symbolic equation**.
  [A one-constant counterexample](PROMOTE.md) has every numerical
  equation. It validates every legal judgment with zero universe
  variables, yet fails the selector test with one free parameter.

Both are statements about the pinned Rocq definition of LeanPort.
The first concerns a particular family of declarative histories. The
second uses the more general `VEnvWF` interface for extra equations.
The [compiler experiments](SINGLETON.md) are separate. None establishes
admission of the pathological environments by Lean or a failure of
the production kernel.

## One family, four thresholds

For E obtained by a successful addition of `Elim.decl W v` with a
well-formed motive v, [Transitions.four_tests](Transitions.v)
gives four equivalences. The numbers name the first selector equation
that contradicts each property.

| Property | Exact condition | First failure |
|---|---|---|
| Full `DefEqInjectivity` | every value of v is 0 | S(1) |
| A sort and product cannot be equal at a sort | every value ≤ 1 | S(2) |
| A type's universe rank is unique up to level equivalence | every value ≤ 2 | S(3) |
| Equality of sorts at a sort implies level equivalence | every value ≤ 3 | S(4) |

At cutoff one every raw program in the [arrow-tree image](../arrows/)
inhabits every proposition. At two, Prop can equal a product at Sort 1.
At three, Prop has type Prop. [Overlap.simultaneous](Overlap.v)
even constructs a single type at any prescribed finite list of
well-formed ranks. [Fragment.fragment_iff](Fragment.v) describes
the resulting equality relation on a low constant-free fragment.

At three there is still a distinction between conversion and equality.
Prop and Sort 1 are connected by a sequence of conversions whose
intermediate types change rank. They have no common type. At four they
are equal at a common sort. See [third_gap and fourth_not_injective](SortPath.v).

Product cancellation at sorted equalities has a different behavior.
It holds at zero and at total collapse. It fails at every strictly
positive finite cutoff. In this family it is equivalent to raw
weak-head preservation with the empty pattern relation. The same
two endpoints characterize parallel soundness. At total collapse
the reason is syntactic legality of the components of any legal
product. See [Transitions.v](Transitions.v) and
[SparseSpectrum.v](SparseSpectrum.v).

## What a symbolic query means

[The ceiling function](../dependent/spectrum/Spectrum.v) gives either
a constant value or an unbounded level. The second case includes
genuinely varying parameters. The presence of a parameter in the
source text is insufficient, since imax can mask it.

* `spectrum_exact` decides a selector query at u by comparing the
  ceilings. Equivalently, **for each** valuation of u there is **some**
  valuation of v giving at least that value. The valuations are
  independent. `pure_order` uses the same comparison for inclusion
  of all constant-free judgments between two such histories.
* At finite cutoff n, define L(a,b) to mean that a and b agree at
  every numerical valuation, or that both are at most n−2 everywhere.
  The precise smallness condition is a+2 ≤ n, also when n is 0 or 1.
  For well-formed levels and contexts,
  [SortSpectrum.v](SortSpectrum.v) gives the following three tests.

| Judgment | Test |
|---|---|
| A path of conversions from Sort u to Sort r | L(u,r) |
| Sort u has type Sort r | L(u+1,r) |
| Sort u equals Sort r at some type | L(u+1,r+1) |

Equality at any specified type T is equivalent to both sorts having
type T. [SPARSE.md](SPARSE.md) explains the graph model and the
second valuation needed for the symbolic cases. For example α+1 and
max(α+1,2) agree in the original graph interpretation at cutoff four.
`symbolic_counterexample` refutes typing Sort α at Sort max(α+1,2).
A different [rank-two construction](TwoMachine.v) uses a masked
argument for a low annotated domain. [TwoProduct.rank_one_strict](TwoProduct.v)
gives a counterexample to an overly strong function introduction rule
for that model. Its [typed beta and eta proofs](TwoSound.v) and
[rank transfer](TwoBound.v) are checked separately.

## Programs and specialization

Consider the term `((render (observe t)) (Sort k)) (Sort k)` for a
closed source program t. The two arguments are inert. The program can
reach their self-application exactly when t weak-head terminates.
[HighObserver.v](HighObserver.v) uses the earlier LeanPort simulation
and standardization results to control reductions under binders.

* At positive finite cutoff n the initial term has every proposition
  type. It can lose every type exactly when t halts **and** n ≤ k+2.
  Choosing k=n gives a halting reduction at every such cutoff.
  The strategy may be weak-head, compatible, or any relation of
  finite runs between them. [SparseSafety.v](SparseSafety.v)
  also gives the Scott-coded diagonal obstruction.
* The endpoint is typable exactly when S(k+3) holds. More generally,
  a well-formed Sort u can be applied to any typable argument exactly
  when the selector test at u+3 holds. [SparseHistory.v](SparseHistory.v)
  proves this for the two-constructor histories.
* In the [promotion example](PROMOTE.md) replace k by a free parameter.
  For every closed source t, **every ground instance preserves every
  proposition** along every compatible path. The generic test can
  still reach an untypable expression. This happens exactly when t
  halts. See [PromotionSafety.explicit_escape](PromotionSafety.v)
  for the identity example, and `no_recognizer` for the diagonal result.

## Extra equations and the executable gate

[SparseRules.Filter.check](SparseRules.v) is a sufficient computable
test for graph agreement of an extra equation. It is exact on selector
equations. [SparseFamily.v](SparseFamily.v) treats well-formed
environments whose rules are selectors or agree at every graph
cutoff. One unbounded selector forces total collapse. Otherwise the
maximum finite selector rank, with default zero, is the exact cutoff.
For the subclass where each non-selector passes the filter at all
cutoffs, `list_exact` decides absence of S(n+1) by checking every
rule in an exact finite inventory at n. The promotion equations
are outside this class.

[Singleton and parameterized examples](SINGLETON.md) test the
executable checker. They exhibit convertible constructor types
with different large-elimination choices and count how many index
positions are needed for distinct data fields. For a successful singleton
admission with a direct family head, [ArityLimit.v](ArityLimit.v)
reads the gate's decision from the unique submitted recursor. In the
case where the result universe can be zero, an extra universe parameter
forces the number of data fields to be at most the submitted index
count. [HeadGap.v](HeadGap.v) tests the limit of the direct-head
hypothesis on actual accepted declarations.

See the [replay guide](REPLAY.md) for the proof records and finite
experiments and the [continuation notes](CONTINUE.md) for open work.
`full_port_complete=false` and `proof_acceptance=false`.
