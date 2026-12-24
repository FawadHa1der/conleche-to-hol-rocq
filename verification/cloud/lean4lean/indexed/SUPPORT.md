# Two output evaluations per support recover every selector

Take a [shared recursor row](SHARED.md) with U ≥ 1 parameters. Its
input level u is public. A question supplies a numerical valuation
and receives the value of the hidden output level v. Both levels
are well scoped. The questioner knows neither the syntax nor any
depth bound for v.

**The worst-case number of deterministic adaptive questions for
total collapse is Θ(2^U).** The same order holds for asking about
selector equality at rank U. These claims range over public inputs.
Some individual inputs have much cheaper tests.

| Problem | Upper bound | Lower bound on one family |
|---|---:|---:|
| Total collapse | 2 · 2^U | 2^(U−1) − 2 |
| Selector equality at rank U | 2 · 2^U | 2^(U−1) − 2 |
| Entire cut profile and escape | 2 · 2^U | At least the same lower bound |

The lower bounds allow arbitrary query heights. The table leaves a
constant factor open. The [earlier exact bounds](SPARSE-OPTIMUM.md)
concern a different input and include a depth restriction for total
collapse. The new bounds require no regularity or depth promise.

## How to read all cuts with one pair of questions

A support s is a binary valuation indicating which coordinates are
positive. Within that support every imax guard has a fixed outcome.
For each enabled coordinate i compute a charge p(i) for u. A zero
charge means that coordinate does not contribute to the maximum.
A positive charge contributes x(i) + p(i) − 1. For x of support s,

    u(x) = max(u(s), max { x(i) + p(i) − 1 | s(i) = 1 and p(i) > 0 }).

[SupportCost.lower and active](SupportCost.v) prove the two directions.
In particular, every enabled charge is at most u(s). The same facts
hold for v with unknown charges q(i). On this support the maximum
of two valuations evaluates to the maximum of their answers.
Across supports this can fail. For u = imax(x,y), the points (3,0)
and (1,1) both fit cut one. Their maximum (3,1) fails.

For a single prescribed cut b, first check c = u(s) ≤ b. Disabled
coordinates stay zero. Put b + 1 − p(i) on each enabled charged
coordinate and b + 1 on each enabled uncharged coordinate. This
point dominates every feasible valuation clipped at b + 1. A single
reply above b detects the crossing. See
[SupportBoard.one](SupportBoard.v).

For **all** cuts together, no loop over cuts is needed to gather the
data. On each support use the following procedure.

1. Ask v at s, obtaining h. Set B = max(c,h).
2. Ask v at the same support with each charged coordinate set to
   B + 1 − p(i) and each uncharged coordinate set to B + h + 1.
   Call the reply y.

[SupportSample.read_cut and read_escape](SupportSample.v) prove the
following exact rules.

| Condition | Consequence on this support |
|---|---|
| y ≤ B | Precisely the cuts c ≤ b < h are crossed |
| B < y ≤ B + h | Precisely the cuts b ≥ c are crossed, without escape |
| B + h < y | Precisely the cuts b ≥ c are crossed, with escape |

Indeed y > B detects a coordinate whose output charge beats its
input charge. That advantage suffices at every cut from c onward.
Since q(i) ≤ h, beating B + h requires a live output coordinate with
zero input charge. Increasing it keeps u bounded and sends v above
every finite bound. Conversely [SupportProfile.escape](SupportProfile.v)
uses the earlier pulse lemma to turn any depth-based escape witness
into this charge condition. Even a large syntactic depth hidden under
disabled guards causes no extra questions.

**Shortening the uncharged probe to B + 1 can lose escape.** Let
u = x. Compare v = x + 1 with w = max(x + 1, imax(y,x)).
The shortened scheme gives identical answers on every support.
At x = 1, w grows without bound with y, whereas v never outruns u
by more than one. Both rows cross every numerical cut.

## From the table to LeanPort

Union the crossed cuts over supports and recursors. Disjoin their
escape bits. A crossing at the largest sampled h persists forever,
since a finite interval has already ended there.
[SupportSpectrum](SupportSpectrum.v) recovers the exact tests for
numerical collapse, total collapse and any well-scoped query level
in a valid declarative block. Each row uses its own width. The
[public-input decision tree](SupportMachine.v) implements any
Boolean test of a single row's table. On actual transcripts the
coordinate ceiling is at most max(u(ones),v(ones)) + v(ones) + 1.

These are equivalences in the installed declarative worlds of
SharedSpectrum. They do not supply executable admissions of bad
recursors. Query counts charge evaluations, with no claim about
the size of expressions, proof terms or running time.

## Why the exponential dependence is necessary

Write U = d + 1 with d positive. Use d ordinary slots and one
signal. Let M be the largest slot and r the number of positive slots.
[SupportWeight](SupportWeight.v) implements u = M + r in LeanPort
by starting at the maximum and taking one successor per enabled
slot. At each step retain the current level by max and guard its
successor by imax against the slot.

The baseline output takes the maximum of d, u and the signal
guarded by all slots. An incomplete guard can contribute at most
M. At the origin the row crosses all cuts below d. With all slots
one the input is d + 1 and the output can grow arbitrarily. This
gives escape and every cut above d. **The sole missing cut is d.**

For each nonempty proper subset S of slots add one more term to the
output maximum. Start at M + 1. For each slot in S take a successor
and guard the result against that slot. A missing slot erases the
running excess. An extra slot outside S adds a successor to u and
cancels the advantage. Thus a change in any answer identifies the
exact slot support S. Give each slot in S the value d − |S| and all
others zero. The input becomes d and the new output exceeds d.
[SupportLadder](SupportLadder.v) proves both facts.

Each alternative therefore changes both the rank-U answer and total
collapse. On the baseline path an adaptive solver must distinguish
every alternative before it can finish. Each question distinguishes
at most one. [SupportHard](SupportHard.v) counts the 2^d − 2 required
questions. The shared transcript argument allows arbitrarily large
queries and adaptive choice of later valuations.

## Learning a complete level, or hiding both sides

For an unknown level e, ask c = e(s) on every binary support.
For each enabled coordinate i ask again with just i raised to c + 1.
The increase is **exactly** its charge. An inactive coordinate gives
no increase. [SupportLift](SupportLift.v) proves this formula and
reconstructs every numerical value from the resulting table.
[SupportSurvey](SupportSurvey.v) proves table equality equivalent to
agreement on all valuations. Its adaptive plan spends

    2^U + U · 2^(U−1)

questions, one per support and one per enabled coordinate.
[SupportJoint](SupportJoint.v) applies this to equality against a
public reference and to two separately hidden levels. For two
hidden levels, [SupportMixed](SupportMixed.v) saves questions by
learning only u and then asking the two output questions per support.
The combined budget is (U + 6) · 2^(U−1). Both stages have fixed
worst-case lengths. Unlike the [regular-output game](BOTH-TOTAL.md),
these strategies work with arbitrary imax expressions on either side.

## Independent checks and next step

Run `node indexed/support.mjs --check` from the Lean4Lean directory.
The independent generator tested 1,200 rows of arity zero through
three, covering 4,500 supports and 247,522 numerical valuations.
It compared 36,000 per-support cut decisions and all support escape
bits with bounded enumeration, including 1,006 positive escape bits.
It separately checked 1,569,408 candidate changes on 54,741 valuations
for d from one to five. All 52 nonempty proper supports repaired the
missing cut in their respective rows. These counts describe finite
tests. The general theorems are the Rocq results linked above.

A next step is to reduce the constant in the public-input bound.
Some finite intervals can be covered by other supports. A useful
test case is a public input with many distinct incomparable maximum
feasible points and a single indispensable crossing. Determine
whether two questions per support can be forced on one transcript.
