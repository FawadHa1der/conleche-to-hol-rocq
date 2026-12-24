# The exact adaptive cost of total collapse

For every positive marker count the cost is **A+3**, except at
width two where it is **2**. [TripleTotal.optimal](TripleTotal.v)
proves both directions for every query budget n. It closes the
[previous gap](LOCK.md) of k queries by making winner tests also
detect free signal lines.

The [public marker output](PEAK.md) is fixed. The hidden input u is
any LeanPort level scoped at width U = h+k+1, with h ≥ 1 markers,
k ≥ 0 outside coordinates and one signal. There is no depth bound
and no promise at zero. A deterministic adaptive machine can ask for
u(x) at any list of natural numbers x. We count exact answers, with
unrestricted local computation and answer sizes. A shorter branch
may pad with ignored queries.

## How much does the extra requirement save?

Let a = 2^h−1 and z = 2^k−1. Use the ordinary low winner count A
and the high winner count P.

    A = az + h(a−1)z + k(z+1)a + h(2^(h−1)−1)
    P = U·2^(U−1) − (h+2)·2^(h−1)

[PeakExact.optimal](PeakExact.v) gives the numerical optimum
N = P+2. Write T for the new total optimum. The total decision
requires numerical collapse and escape. The escape test can rule
out expensive cases early. The converse implication fails, and
[TripleGap.positive](TripleGap.v) proves T < N at every split.

| h | k | Width | N | T | Saving |
|---:|---:|---:|---:|---:|---:|
| 1 | 0 | 2 | 3 | 2 | 1 |
| 1 | 1 | 3 | 11 | 6 | 5 |
| 1 | 4 | 6 | 191 | 82 | 109 |
| 9 | 7 | 17 | 1,111,298 | 1,107,981 | 3,317 |

[TripleRatio.sharp](TripleRatio.v) proves **82N ≤ 191T**, with
equality exactly at h=1, k=4. Its `twice` theorem proves N > 2T
exactly when h=1 and k ≥ 2. At h=1 and k positive the formulas
reduce to N = (k+2)·2^(k+1)−1 and T = (k+1)·2^k+2. For h ≥ 2 an
induction on k gives N < 2T.

For U ≥ 3, N−T = (1+2h+k)·2^k−h−2. At fixed width, changing
(h,k+1) to (h+1,k) decreases the saving by
(2h+k+1)·2^k+1. One marker gives the largest saving.
The largest **total cost** follows the
[marker optimum](MarkerSplit.v). Take floor(U/2) markers and
increase this by one for odd U ≥ 5 or even U ≥ 18.
[TripleGap](TripleGap.v) proves these statements separately.

## Three questions do two jobs

Write b = U+1 and c = U+2. A hit at n is some x with
u(x) ≤ n < v(x) for the public output v. The earlier
[decision criterion](FilterHit.v) asks for zero at the origin,
hits at b and c, and either a free nonsignal axis or a free line.
A free axis has price zero at its unit vector. A free line has
constant price as we vary the signal from zero upward, fixing
either one outside coordinate or all markers at one.

Fix an outside coordinate y, let t be the signal and set every
other coordinate to zero. For either cut n = d+2 the ordinary
winner tests contain three rows.

| Row | y | t |
|---|---:|---:|
| Anchor | d+1 | 0 |
| Outside winner Y | d | 1 |
| Signal winner S | 1 | d |

Query the anchor for r. Set q = 1+max(d,r) and ask (1,q) for v′.
The line is free iff v′ < q. For the third question, choose S when
v′ ≤ q+2 and Y otherwise. This last answer is ≤ n iff at least one
of Y and S would cost ≤ n.

On this positive support u is monotone and grows by at most the
increase in t. Once it has risen above its value at t=1 it grows
by the full further increase. [SideGame.through](SideGame.v)
proves the propagation law by induction on the level, including
imax. If v′ > q+2, S already costs more than d+2. Otherwise,
if S costs more than d+2 it cannot have risen above the price at
t=1. Monotonicity then rules out Y as well.

[SideStatic](SideStatic.v) shows a real adaptive advantage in
this local decision. With h=k=1, zero origin and known anchor
price 5 at d=2, deciding both line freedom and the two-winner
disjunction requires **two more adaptive questions or three
fixed questions**. Three witness pairs force disjoint regions
for the fixed queries. This local lower bound concerns those two
outputs together.

[TripleRow](TripleRow.v), [TripleShape](TripleShape.v) and
[TriplePack](TriplePack.v) place disjoint triples in the actual
winner lists. [TripleRead](TripleRead.v) gathers the first two
answers for each side. [TripleAsk.exchange](TripleAsk.v) recovers
the disjunction for the whole list from the recorded anchors,
one chosen winner per side and the untouched rows.
[TripleFill](TripleFill.v) gives the bounded final scan.

## Reaching the lower bound

Ask the marker point p first. It sets every marker to one and
everything else to zero. The following construction handles k ≥ 1.

* **u(p) > b.** The lower hit implies the upper one by
  [PeakSpectrum.partial](PeakSpectrum.v). Use A questions for the
  lower rows with the replacements above. Each outside line test
  is now included. A zero on any of these winner rows gives a
  free nonsignal axis. If skipping a row loses a zero, that row
  used the outside coordinate, so its anchor also costs zero.
  [TripleAxis](TripleAxis.v) proves completeness. Ask the origin
  and the all-marker line at signal 1+u(p) for a total of A+3.
  See [TripleHeavy](TripleHeavy.v).
* **u(p) ≤ b.** The lower hit is known. Ask the signal unit vector.
  If positive, testing the h+k nonsignal axes suffices. Otherwise
  gather the first two answers on all k high triples. There remain
  A+1−2k questions, at least h+1. With no free outside line use
  the h marker axes and the all-marker line. A free outside line
  of price at most c supplies the higher hit itself. See
  [TripleLight](TripleLight.v).
* **An expensive free outside line i.** Its recorded ray price is
  its base price. Every row using i costs more than c, so discard
  them. The [earlier count](FilterBudget.v) bounds the remaining
  list, including the pulse, by A−1. It still has the triples for
  k−1 other sides. Reuse their recorded answers to save 2(k−1)
  questions. The resulting upper bound A+1−2k fits the available
  budget. See [TripleShort](TripleShort.v).

[LastTotal.necessary](LastTotal.v) supplies the matching lower
bound for U ≥ 3. The k=0 cases use [LastTotal.exact](LastTotal.v)
and [PeakStaticCost.adaptive_optimum](PeakStaticCost.v).

## Tests and scope

* `node sidegame.mjs --check` compared 476,784 decisions on 26,488
  levels with a separate interpreter for the positive signal slope.
  For u = imax(y+3,t) and d=2 the anchor costs zero. Setting q=r+1
  chooses Y at price 5 and loses S at price 4. The anchor would hide
  the error in a full decision, so this control checks the pair.
* `node triples.mjs --check` tested 43,739 finite cases at 15
  positive splits. All agreed with direct valuation tests.
  For 37,695 cases the script also scanned a Cartesian grid for
  all cuts through c and for escape. Without padding, 5,005 runs
  reached A+3 queries, including 242 with expensive-side filtering.
  Shifting the choice threshold by one gave four wrong answers.
  The script also checked integer formulas on 130,816 positive
  splits through U=513.
* The [paired kernel checks](REPLAY.md) cover 15 new Rocq modules
  and 61 new closed queries. The finite tests exercise the
  construction separately.

No result here bounds wall time or gives a general procedure for
admitting declarations. The two-hidden-level problem has a
different oracle. [A separate depth theorem](DEPTH.md) shows
exactly how the answer changes when the machine knows a sufficiently
large upper bound in advance.

`full_port_complete=false` and `proof_acceptance=false`.
