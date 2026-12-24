# How many recursors does collapse need?

**There is no constant bound.** For every positive H there is a
well-formed declarative block of H + 2 unary recursors which collapses
the theory. Remove any one of them and total collapse fails. Conversely,
for any finite block in the class below, if H is the maximum nesting
depth of successors in its motive levels, **H + 2 always suffice**.
We can retain the original order, names, arities and rules, and preserve
selector equality even after any common valid addition to the block.

The earlier [two-recursor theorem](INDEPENDENT.md) fixes the selector
rank to the first parameter. Here the selector rank itself can be an
arbitrary level expression. This one change permits arbitrarily long
chains of essential rules. The proofs are about LeanPort's **declarative**
judgments. They do not exhibit successful admission of a collapsing
block by the executable.

Even the single-recursor case has a nontrivial decision problem.
[One recursor suffices to encode Boolean satisfiability](CNF.md)
with maximum output depth one.

## A six-rule example

Let S(j) mean that the Church selectors which return their first and
second arguments are definitionally equal at rank j. Rank zero holds
by proof irrelevance. The spectrum is downward closed. A row transfers
S(input) to S(output) at every simultaneous instantiation of its parameters.

| Input | Output | What is lost on deletion |
|---|---|---|
| 0 | 1 | S(1) |
| 1 | 2 | S(2) |
| 2 | 3 | S(3) |
| 3 | 4 | S(4) |
| max(x,4) | x+1 | S(5) |
| 5 | x | S(x) for a free x, while every numerical rank still passes |

Even constant rows have one parameter, possibly unused. At rank 4
the penultimate rule can first raise the current bound. At rank 5
the last rule can send the output to a fresh variable. Without the
penultimate rule the last one can never fire. Without the last rule
the successor can run forever on numerals, but it cannot make the
transition from a fixed input to an unbounded output.

[SharedSharp.full, indispensable and lower_bound](SharedSharp.v)
prove the construction for every H, with H constant steps, one
successor step and one free output. For H > 0 its maximum output
depth is exactly H. Any valid selection of original entries that still
collapses must contain **every** entry. This lower bound concerns
retaining entries. It allows reordering and does not address synthesizing
entirely new recursors to replace the originals.

## What is actually installed

[SharedDecl.trace](SharedDecl.v) installs one inductive declaration
in the empty environment. The indexed proposition B and constructors
L and R still have one universe argument each. The index type T(u)
is the Church selector type at u. The two constructors inhabit
B(u) P(u) and B(u) Q(u), with P and Q the two selectors.

For each fresh recursor name n, choose an arity 1 + K(n) and two
well-scoped level expressions u = J(n) and v over those parameters.
The motive takes an index i of T(u) and a proof t of B(u) i and
lands in Sort v. The signature also binds the two branch values
and the major arguments. Both computation equations are closed under
the motive and branch binders. The proofs check the signatures,
equations, name conditions and LeanPort history. They permit repeated
use, omission and sharing of variables in u and v, including under
`imax`. The list of recursors can be empty.

[SharedTransfer.activate](SharedTransfer.v) opens both equations.
Under S(u) the indices convert, so proof irrelevance compares L and R
after conversion. A constant motive at v compares two arbitrary
branch values and recovers S(v). The argument works after a common
universe substitution for u and v. This is a typed derivation in the
installed environment, independent of any numerical search.

## Two tests decide all selectors

For an assignment x of natural numbers write u(x) and v(x) for the
two evaluated expressions. Let d(e) count the largest number of
successors on a root-to-leaf path in e. The maximum output depth H
is zero for an empty list.

* A block **crosses b** if some row and some x give
  `u(x) ≤ b < v(x)`.
* A block **escapes** if some row and some x give
  `u(x) + d(v) < v(x)`.

The row and assignment can vary between tests. With no variables
left free in the query, S(k) holds exactly when every cut from 0
through k − 1 is crossed. Numerical collapse holds exactly when
all cuts through H inclusive are crossed. **Total collapse is
numerical collapse together with escape.** Numerical collapse covers
all legal typed equality judgments at zero universe parameters in
well-formed term contexts. Total collapse covers all universe arities.

For an arbitrary well-scoped query level, [SharedSpectrum.exact_test](SharedSpectrum.v)
uses the old `Spectrum.ceiling` test. A constant level reduces to
the numerical test at its value. An unbounded level reduces to the
total test. The level syntax has no third case.

### Why these tests are exact

1. From S(b), use downward closure to reach the input of a crossing
   row, instantiate the rule with numerals and descend from the
   output to b + 1. Conversely, at a missing crossing the cutoff
   graph hierarchy validates **every** recursor in the same environment.
   It observes the difference between the two selectors at every
   higher numeral. See [SharedGraph](SharedGraph.v) and
   [SharedBounds.barrier](SharedBounds.v).
2. A crossing at H gives a crossing at H + k by increasing all positive
   variables by k, leaving zeros alone. No level increases by more
   than k. A value already above its own successor depth increases by
   exactly k. In particular every `imax` guard keeps its zero status.
3. Given escape, put b = u(x). Replace variables at most b by their
   minimum with 1. Replace the others by one plus a single free
   variable t. The input stays at most 1 + d(u) for every valuation
   of t and hence is constant. The output exceeds t for every t.
   Numerical collapse therefore activates this rule at a fixed input
   and produces an unbounded selector equation. See
   [escape_instance and activation](SharedSpectrum.v).
4. Without escape every output is bounded by its corresponding input
   plus d(v). After any common substitution, fixed inputs necessarily
   give fixed outputs. The eventual graph hierarchy validates the whole
   block and separates the selectors at a free variable.
   [SharedBounds.trapped](SharedBounds.v) proves the negative direction.

[SharedLevel](SharedLevel.v) and [SharedSearch](SharedSearch.v) justify
the executable tests. Clip each coordinate at b + 1 when testing a
cut. For escape it suffices to search up to d(u) + d(v) + 2 inclusive,
using the substitution in step 3 at t = 1 + d(u) + d(v). Missing
coordinates default to zero and values beyond the declared width
cannot affect a well-scoped expression. Search is finite and can
still be exponential in the arity.

### Why arbitrary arrow trees appear earlier

[SharedProgram.program_exact](SharedProgram.v) proves that crossing
**zero alone** is equivalent to universal typing of scoped, independently
labelled arrow-tree programs under the existing proof-slot and
propositional-leaf hypotheses. It also proves the corresponding
reader formulation. This first crossing rules out `DefEqInjectivity`.
Once it holds, head preservation, sorted product cancellation and
parallel soundness are each equivalent to total collapse. Failure
to cross zero leaves full injectivity undecided by these results.

## Common additions and the sharp upper bound

The [exact invariant](SharedContext.v) under common additions is the
set of crossed cuts together with one escape bit. It suffices because
both components combine by union. It is necessary by two kinds of
single fresh recursor tests.

* With input x and constant output b the new row covers exactly the
  cuts below b. S(b + 1) now reports whether the original block
  crossed b.
* With input x and output x+1 the new row covers every cut and
  supplies no escape. S(x) at a fresh level now reports precisely
  the original escape bit.

These extensions use the same arity assignment on both sides and
agree with the specified input levels on all old names. They add
recursors inside one declaration. They do not quantify over arbitrary
future declarations or arbitrary judgments involving recursor names.

A tail can start later than H. For example max(x,8) → x+1 first
crosses at 8 although its output depth is 1. To compare two blocks
it suffices to inspect the escape bits and the cuts through the
largest of their output depths and **one plus** their input depths.
[SharedTail](SharedTail.v) proves this by decreasing positive
variables, flooring them at 1. [SharedCompare.compare_exact](SharedCompare.v)
checks that finite comparison against all common extensions.

Finally, [SharedSupport.compress](SharedSupport.v) retains at most
one row for each crossed cut below H. Above or at H, the crossed cuts
form an empty set or a final segment. Retain one witness to the first
crossing there, and one escape witness if present. Filtering the
original list by these names removes duplicates and preserves validity.
This proves the H + 2 bound even when some rows are initially dormant.

## Independent finite checks

[shared.mjs](shared.mjs) enumerates all 411 syntax trees through five
nodes over zero and two variables, with successor, max and imax.
It compares grid evaluation with a separate calculation of affine
maxima on the four zero patterns. Across 168,921 ordered input/output
pairs and 1,689,210 cut tests, the two methods agreed. Of 84,922
rows admitting escape, 10,962 had no escaping all-positive pattern.
For example imax(x,y) → x can escape at y = 0. Replacing imax by
max prevents escape.

The script also checks direct finite closure for 676 pairs of
observed profile representatives and 348 individual deletions in the
first 24 positive-depth ladders. These are experiments. The universal
claims above use Rocq proofs and [recursive replay](REPLAY.md).
The affine optimization in the script has no general Rocq proof here.
