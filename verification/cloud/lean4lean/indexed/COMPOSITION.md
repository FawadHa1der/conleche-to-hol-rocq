# What two recursors can do together

Consider the [indexed proposition with two selectors](LIMIT.md).
At level u its constructors have types B(P u) and B(Q u), where P
and Q return the first and second arguments of a Church selector.
Keep those signatures fixed. Give each dependent recursor a fresh name
and one motive level v(u). All recursors share the universe parameter
of the family. Each has the same five arguments and both correctly
typed constructor equations.

**Two recursors with separate cutoffs 1 and 0 can force every numerical
selector equation together.** Another pair with those same separate
cutoffs stops at 4. In both examples the symbolic equation at a fresh
universe parameter fails.

| Recursors in one block | Iteration from zero | Passing numerical ranks |
|---|---|---|
| constant 1 | 0, 1, 1 | 0 to 1 |
| imax (u+1) u | 0, 0 | 0 |
| imax 4 u | 0, 0 | 0 |
| 1 and imax (u+1) u | 0, 1, 2, 3, … | all |
| 1 and imax 4 u | 0, 1, 4, 4 | 0 to 4 |

The first rule supplies a positive input. Only there does the second
rule start to contribute. [MultiExample](MultiExample.v) checks the
individual and paired results and shows no subblock with at most one
recursor preserves the first pair's spectrum. Both are well-formed
declarative `VDInduct` histories from the empty environment. **The
executable rejects both proposals.** Its precise boundary and the
arbitrary-arrow program correspondence are in [MACHINE.md](MACHINE.md).

## The exact criterion for any finite block

Write S(k) for equality of P and Q at level k. Let F(n) be the
maximum of all the numerical motive values at n, with empty maximum
zero. A barrier b is a number for which F(b) ≤ b.

* [MultiDecl](MultiDecl.v) proves that distinct names fresh for B, L, R
  and well-scoped levels suffice to form a declarative history with
  all the signatures and equations. In particular the two equations
  of a recursor do not justify each other's typing.
* [MultiTransfer](MultiTransfer.v) works in any well-formed host
  supporting the named signatures and rules. S(u) implies S(v[u]).
  For a nonempty list some actual recursor attains F(n) at each n.
  The witness can change between steps.
* [MultiGraph](MultiGraph.v) reads the motive of each recursor from
  its signature. The same graph interpretation validates every
  constructor equation at each common barrier. A separate eventual
  model works even with no finite barrier.

[MultiSpectrum](MultiSpectrum.v) therefore gives three equivalent tests.

    S(k)  ⇔  k ≤ some iterate of F starting from zero
          ⇔  k ≤ every barrier.

If some motive is positive at zero and some motive eventually equals
u+c with c positive, every numerical rank passes. Different recursors
may witness these conditions. This is equivalent to collapse on **all
legal judgments at universe-parameter count zero**, including open term
contexts. In every other case F(F(0)) is the exact last passing rank.
A symbolic level with a finite ceiling uses that numeral. Every
unbounded symbolic query fails. In particular no such finite block
gives total collapse.

These results give the same selector spectrum as a single recursor
with level the pointwise maximum. The proofs neither install a
maximum recursor nor identify arbitrary recursor terms.

## Why testing in isolation misses a distinction

The blocks with just `imax (u+1) u` and just `imax 4 u` agree on
all selector queries, including symbolic ones. They agree on all
the sort tests, the universal programming properties and the crossed
constructor test below. Adding the same constant-one recursor to
each distinguishes them at S(5).

[MultiContext.contextual_exact](MultiContext.v) decides whether any
common recursor list can distinguish two blocks by a selector test.
Here an extension means adjoining recursors **inside the same block**,
retaining distinct names and well-scoped levels. It does not mean
redeclaring B in an existing environment or appending arbitrary
declarations.

1. Compare whether zero is a barrier.
2. Compare the least positive barrier, with a separate value for none.

For positive b, the barrier test is exactly the absence of a positive
eventual offset together with F(1) ≤ b. Thus the positive barriers
form a final segment or are absent. [PairInvariant.profile](PairInvariant.v)
stores the zero test and the predecessor of the least positive
barrier when one exists. Under a common extension, barrier sets
intersect with the same set. Conversely S(1) in the original block
tests the zero barrier. After adding a single fresh constant-one
recursor, failure of S(b+1) tests the barrier b for each b ≥ 1.
This proves the necessity of the criterion and gives a separating
experiment when the profiles differ.

**Two of the original recursors always suffice even under every such
extension.** Retain a witness for the start and one for the eventual
growth, or a maximizer at one when no motive has positive offset.
Repeated witnesses need only one entry. The result allows the empty
list. [MultiObservations.two_preserve](MultiObservations.v) keeps the
following tests together, comparing valid contexts in each world.

* The whole numerical and symbolic selector spectrum and numerical
  collapse.
* Conversion paths between sorts, sort typing and sort equality at
  some type.
* Universal labelled program typing and typing through the expression
  reader.
* Typing of L at the opposite constructor's fibre.

The result concerns these observations. No claim of equality of full
theories, executable admission, or evaluation costs follows from it.

## Which observations carry which information

[MultiProgram](MultiProgram.v) proves that in this family S(1),
universal labelled programming, the generic identity judgment and
equality of the fixed Prop selectors all hold exactly when F(0) > 0.
At a zero start a graph assignment distinguishes a variable proposition
from a product. This rules out universal programming without assuming
injectivity. The earlier [Hidden case](Contrasts.v) shows why the
criterion must stay restricted to this family.

[MultiProbe](MultiProbe.v) changes the interpretation of B by an atom
observable in the proposition itself. Its decoding in a product
domain stays unchanged. [MultiIndex.crossed_constructor](MultiIndex.v)
then proves, in any valid context, for well-scoped u,

    L u : B(Q u)  ⇔  F(0) > 0 or u is equivalent to zero.

The converse uses a conversion path from the constructor's declared
type. It requires no cancellation of products. This is a constructor
typing test. A full call to the recursor requires additional arguments.

[MultiMark](MultiMark.v) adds a secondary valuation to both the finite
and eventual graph models. The unmarked eventual model gives identical
codes to u+1 and max(u+1,2). Nevertheless no conversion path connects
these sorts, even in the numerical limit. [MultiSort](MultiSort.v)
gives exact tests for paths, typing and equality. Two blocks agree on
all three precisely if they agree on S(k) at every k ≥ 3. Sorted sort
injectivity alone holds exactly when S(4) fails.

## Independent finite experiment

[context.mjs](context.mjs) constructs distinct evaluation tables by
dynamic programming over expressions through 11 nodes on inputs 0 to
16. It enumerates extensions and computes downward closure directly.
No results are read from the prover or from the earlier script.

Among 155 tables there were 12 observed cutoffs and 20 barrier profiles.
Of 5,884 unordered pairs with matching cutoffs, 197 were distinguished
by extension. Among 608,685 triples of distinct tables, 13,618 required
two members for their barrier set. None required three. For 12,435
triples the full maximum table did need all three. [JoinLevel.triple_sharp](JoinLevel.v)
separately proves that matching even the first three iterates can
require three members.

A monotone table equal to the identity except at 2, where it gives 3,
defeats the test with initial ranks 0 and 1. Starting at 2 distinguishes
it from the identity. Thus monotonicity alone would not justify the
restricted basis. The finite counts use a cap of 16. Reaching that
cap is experimental evidence of reaching 16 only.
