# The complete selector spectrum of the public penalty

Fix d ≥ 1 and [the public penalty input](SPARSE.md) u with 2d + 1
parameters. Hide any scoped LeanPort output level v. A question gives
the oracle an arbitrary finite list of natural numbers and receives
v evaluated at that valuation. Adaptation is deterministic, the input
is free and missing coordinates default to zero. The answers concern
the single-row [declarative world](SHARED.md).

The [depth-one result](SPARSE-OPTIMUM.md) extends to **every successor
depth**. There are also sharp bounds without a depth promise. Let D be
a known upper bound on depth when available. Let c be the actual value
of v on the all-ones list. In the last two rows, the ceiling is charged
on each transcript according to its own c, whether the strategy asks
for c or skips it.

| Decision | Depth promise | Minimum worst-case calls | Least coordinate ceiling |
|---|---|---:|---:|
| Total collapse | D = 0 | 1 | 1 |
| Equality at rank k ≥ 2 | None | 2^d + 2 | k |
| Total collapse | D ≥ 1 | 2^d + 1 | D + 2 |
| Equality at every finite rank | D ≥ 1 | 2^d + 2 | D + 1 |
| Total collapse | None | 2^d + 2 | c + 1 |
| Equality at every finite rank | None | 2^d + 3 | c + 1 |

The two minima on each row are attainable together. Extra calls
cannot reduce the stated ceiling. Increasing the ceiling cannot
reduce the call count. See [PenaltyOptimum](PenaltyOptimum.v),
[PenaltyRank](PenaltyRank.v) and [PenaltyNumerical](PenaltyNumerical.v).
For total collapse, giving exact depth D instead of an upper bound
makes no difference. A disabled `imax` branch can pad the syntactic
depth while preserving every answer and the whole collapse decision.

## One assignment suffices for all positive cuts

Write s for the signal, the first coordinate. A complete word w
picks exactly one of each pair of slots. Its encoding E(w,t) uses
signal t, ones on the chosen slots and zeros on their opposites.
Then u(E(w,t)) ≤ 1 for **all** t. Write L(t) for the valuation
with every coordinate t. Let A be the test v([1]) > 0. Its list
has just one entry, so all slots are zero.

[PenaltyRay.ray](PenaltyRay.v) proves that total collapse is equivalent
to A and existence of one word w with v(E(w,t)) ≥ t for every t.
An escape witness has signal strictly above u, since u already
dominates all slot values. Opposite slots cannot both be positive.
Fold every positive slot down to one and send the signal to any
positive t. The [pulse lemma](SharedLevel.v) preserves output at
least t. Completing the assignment preserves this lower bound.
Conversely, one such word crosses every cut b ≥ 1 by setting t to
b + 1. It supplies a gap by taking t above depth(v) + 1. Test A
settles the remaining cut zero.

For any C ≥ c, the word test reduces to v(E(w,C+1)) > C.
At signal one, the output on this word is at most c. A strict
increase over that answer certifies domination of every signal
on this word. Along a fixed tail, each `imax` guard keeps its
positivity as the signal varies through positive values. The
proof of [responsive](PenaltyRay.v) follows the increasing branch
through the syntax. This explains why a second sweep for cut two is
unnecessary. With a depth bound take C = D + 1. Without one evaluate
v(L(1)) first. Both strategies are in [PenaltyUpper](PenaltyUpper.v).

## A single finite ceiling or every finite rank

For b ≥ 1, [PenaltyCut.cut](PenaltyCut.v) identifies exactly two
ways to cross b. Either v(L(b)) > b, or a word carries every signal.
Indeed, if v rises above the diagonal value on a witness with u ≤ b,
only the signal can have increased above b. Completing its support
and moving that signal to t preserves a lower bound of t by
[the propagation lemma](PenaltyCut.v).

The diagonal is itself simple. For c > 0, the test v(L(b)) > b holds
exactly when b < c or v(L(c)) > c. Along positive diagonals each
active parameter has slope one, and constants have slope zero.
The structural lemma `project` proves the needed inequality without
assuming an `imax`-free representation.

[PenaltySpectrum.selectors](PenaltySpectrum.v) gives the full
classification, including open levels.

* If A fails, only finite rank zero succeeds.
* If total collapse holds, all finite and unbounded selectors agree.
* Otherwise, with A true, v(L(c)) > c gives every finite rank.
  If that comparison fails the successful finite ranks are exactly
  0 through c. Unbounded selectors fail in both cases.

Thus a fixed rank k ≥ 2 needs A, one diagonal at k − 1, and one
word sweep with signal k. A decision for **all** finite ranks can
ask for c and then use rank c + 1. When c = 0, A is already false.
For known D ≥ 1, rank D + 1 suffices by persistence above depth D.
The distinction matters even for v = 1 + u. Every finite cut is
crossed, yet the excess over u stays bounded.

## Why the extra calibration call is necessary

At fixed D ≥ 1 the [disjoint word family](SparseLastCost.v) forces
2^d + 1 questions. For the finite-rank problem the
[inconsistent assignment](SparseConflictCost.v) costs one more.
On all depth-one outputs, rank two implies every finite rank by
raising positive coordinates. Thus the same family applies at every
k ≥ 2 and to numerical equality. To force height k, compare
max(k − 1,u) with max(k − 1,u,s). They agree through k − 1, while
only the latter reaches rank k.

For total collapse [PenaltyHeight](PenaltyHeight.v) compares
max(1,u+D) with the same expression augmented by `imax(s,p₀)`.
The latter can carry every signal. The guard needs a positive first
slot p₀, which already forces u ≥ 1. Consequently the answers agree
through signal D + 1. Their all-ones value is D + 1. This argument
also realizes every positive value of c, allowing D = 0 in the
pair. To force height one at c = 0, compare zero and the signal.

An unbounded-depth strategy can choose an arbitrarily high first
valuation. A delayed output can mask that specific query.

* For total collapse replace v by max(v, `imax(u+M,u)`). The
  additional term vanishes on cut zero and stays at most M + 1 on
  every encoded word. The collapse answer is unchanged by
  [PenaltyDelay.invariant](PenaltyDelay.v).
* For numerical equality replace v by max(v, `imax(M,u)`).
  The term preserves cut zero and every cut from M upward.
  [PenaltyMask.preserves](PenaltyMask.v) uses the spectral
  classification to recover the entire numerical decision.

If the first query has positive input, take M one above its largest
coordinate. Every depth-one competitor now gives the same initial
answer. A simulator answers that question for free, then computes
each masked answer from one ordinary oracle call. If the first input
is zero, restrict to the baseline and positive alternatives. All
give one there. The second query is now fixed and can also be
answered for free, choosing M for it as needed. Counting the
remaining disjoint alternatives again forces the extra call.
[PenaltyLower](PenaltyLower.v) and [PenaltyAdversary](PenaltyAdversary.v)
handle both orders. No uniform finite ceiling is adequate in the
absence of a depth bound.

## Independent search and failed rules

Run `node indexed/penalty.mjs --check` from `verification/cloud/lean4lean`.
The program generates expressions over zero, parameters, successor,
max and imax. It merges identical grid tables within each exact
syntax-size and depth class. The comparison scans all grid points
through height D + 2, marking every witnessed cut and testing for
an excess above the actual expression depth. No Rocq logs enter
the experiment.

| Pairs | Max syntax size | Max depth | Points per grid | Tables | Finite ceiling | All finite only | Total | Errors reusing signal three |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 8 | 3 | 216 | 2,490 | 635 | 355 | 1,500 | 234 |
| 2 | 6 | 2 | 3,125 | 1,559 | 634 | 358 | 567 | 84 |

The revised tests had zero mismatches. The old depth-one rule gives
false positives at depth two. For example v = u + 2 returns three
on both d = 1 word probes at signal three, yet cannot escape.
Calibrating from the origin alone also fails. Compare
max(1, `imax(u+D,u)`) with that same expression augmented by
`imax(s,p₀)`. Both origins equal one and their observations agree
through height D + 1. The script checks this for D in {1,2,3,7,17}.

These finite searches are experimental. The general theorems concern
deterministic value access on this public family. They establish
neither executable admission of a collapsing recursor nor the full
port. `full_port_complete=false` and `proof_acceptance=false`.

## Next test

Extend the classification to public inputs with two free signals
whose conflicting supports interact. Check whether a diagonal plus
one sweep over maximal consistent supports still suffices. A witness
above the diagonal may now use either signal. Try simultaneous pulses
first and test whether the assignment family can still force disjoint
changes for a matching cost lower bound.
