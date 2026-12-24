# Two cuts decide the numerical spectrum

**Later result.** [Exact escape and tighter bounds](LOCK.md)
settle the adaptive escape problem for a zero origin and
establish the total-collapse interval A+3 through A+k+3 above
width two. This supersedes the total upper bound and the escape
gap recorded below. The numerical optimum remains P+2.

In the [marker family](MARKER.md), one extra numerical rank
settles **all** numerical ranks. Total collapse still depends on
escape. In particular, even knowing that every numerical rank holds
does not make a fixed finite list of level queries sufficient at
width three or more.

## The setting

Use one row, h ≥ 1 markers, k ≥ 0 outside coordinates and a signal t.
Write U = h+k+1, b = U+1 and c = U+2. The unknown input u can be **any**
U-scoped LeanPort level, with no bound on its syntactic depth. A query
returns the exact natural number u(x) for a chosen valuation x.
The counts below measure oracle calls. They place no bound on the
size of the values, the time for local computation or kernel resources.

Let L and R be the marker and whole-row prices from [MarkerWorld](MarkerWorld.v).
Each is zero on empty support and otherwise the maximum plus support
size plus one. Let o be the outside maximum. Let G(z) successively
apply imax to z with each marker as second argument. Use

    D = max(imax(R,o), L)
    r = max(D,G(c))
    v = max(b,r,G(t))

Unless stated otherwise v is public. A hit at j means
u(x) ≤ j < v(x) for some x. The rank n asks for equality of the
selectors at the numeral n. In the associated environment, numerical
collapse means that definitional equality is equivalent to legality
at universe arity zero. Total collapse requires this equivalence at
every universe arity. The row width U and this latter arity are
different parameters.

## All ranks

[PeakSpectrum.spectrum](PeakSpectrum.v) gives the entire initial
segment. The origin is the all-zero valuation.

| Condition in order | Ranks that hold |
|---|---|
| u(0) > 0 | 0 alone |
| u(0) = 0 and no hit at b | 0 through b |
| u(0) = 0, hit at b and no hit at c | 0 through c |
| u(0) = 0 and both hits | Every natural number |

The constant one, r, [GuardBlock.block](GuardBlock.v) and the
zero level give the four cases. When u(0)=0 the origin covers all cuts below b.
The output depth equals c, so a witness there can be raised to every
larger cut. [PeakSpectrum.all](PeakSpectrum.v) identifies the last row
with numerical collapse. For total collapse one also needs a valuation
with u(x)+c < v(x). This is the precise escape condition used here.
The maximum of all U coordinates already gives numerical collapse
without escape, at input depth zero, by [PeakStatic.infinite](PeakStatic.v).

One can choose which expensive test to make. Read the origin and
the point p with all markers one and everything else zero. If u(p) ≤ b,
then p witnesses the first hit. Otherwise **every** witness at b
has a missing marker, since p is the least full-marker valuation.
On such a support the output reduces to max(b,D), with D of depth b.
Raising the positive entries by one takes a hit at b to one at c
by [PeakCuts.grow](PeakCuts.v). So this branch only needs the
[lower test](GuardCover.v).

## The higher cut

Put

    P = U·2^(U−1) − (h+2)·2^(h−1).

[PeakLower.exact_cut](PeakLower.v) proves **P+1** necessary and
sufficient even with adaptive queries. For each whole-row support
having a live outside coordinate, take each live index as winner.
Separately take every marker-only support and each of its live
indices. A support of size j receives ones on all live indices except
the winner, which gets c−j. Even on the full support this is at
least two. One further query has all markers one, no outside support
and signal c+1. [PeakBatch.cover](PeakBatch.v) places a listed witness
below any valuation with v(x)>c. Monotonicity of u finishes the test.
[PeakCount](PeakCount.v) proves the count and that at fixed U the
one-marker split strictly exceeds any split with more markers.

For the lower bound take q = max(D,G(t)). It misses c. Edit R or L
at exactly one winning position, or remove G(t) altogether.
[PeakRepair](PeakRepair.v) and [PeakEdit](PeakEdit.v) give a witness
for each alternative. [PeakPack](PeakPack.v) proves the detection sets
pairwise disjoint even away from the listed probes. Every adaptive
procedure must separate every alternative along its path on q.
The pulse deletion cannot be detected where a price edit is visible.

All the alternatives also pass the earlier numerical tests. A second
version of each alternative, obtained by taking its maximum with one,
fails the origin test. It agrees with that alternative wherever q is
positive. [GuardBudget.saving](GuardBudget.v) therefore reserves one
more query. An earlier choice max(D,t) fails this argument. At a
signal-only valuation it is positive while D is zero, so the shifted
deletion can be detected there too. Gating t repairs the proof.

| Fixed v, arbitrary u | Lower | Upper |
|---|---:|---:|
| Hit at c | P+1 | P+1 |
| Numerical collapse, equivalently rank c+1 | P+2 | P+2 |
| Total collapse | [earlier rank bound](GUARD-RANK.md) | P+h+k+5 |

For the last lower bound see [GuardRaised.hidden](GuardRaised.v).
[PeakExact](PeakExact.v) gives the two adaptive upper bounds.
For h=9, k=7 we obtain P=1,111,296. Numerical collapse costs exactly
1,111,298 queries. The total-collapse upper bound is 1,111,317. A numerical lower bound does not automatically transfer
to the stronger decision problem.

## Closing the last query gap

[PeakExact.optimal](PeakExact.v) proves that the shifted alternatives
give the **exact** cost of numerical collapse. Reading the origin,
then the marker point, then choosing a batch as in
[PeakMachine](PeakMachine.v) spends one too many. The improvement
comes from changing when we read the point.

1. Pair each lower-cut winner probe with its higher-cut version,
   which has the same support and one more unit on the winner.
   The lower list here excludes the all-marker point. Probe the high
   versions in order. A miss rules out its paired low hit by the unit
   step bound in [PeakInterpolate](PeakInterpolate.v).
2. At the first high hit, only the lower cut remains. Read the
   marker point and try the still possible low probes, including
   the one at this hit. There is room since at least the signal
   pulse was held in reserve.
3. If all paired probes missed, the marker point is the only way
   left to pass the lower cut. Scan the remaining high probes except
   **one**. If one hits, use the last query for the marker point.
4. If none hit, take the reserved high probe y, on just the full
   marker block with winner zero. Ask instead for x with that winner
   one unit lower. Accept iff u(x) ≤ b.

For the last step, p, x and y have identical support. They differ
only in the first marker, whose values are 1, k+2 and k+3.
[PeakStep.shortcut](PeakStep.v) proves

    u(x) ≤ b    iff    u(p) ≤ b and u(y) ≤ c.

The forward direction is monotonicity and a unit step. For the
reverse, if u(x)>b while u(p)≤b, then u must grow strictly again
from x to y. This follows by structural induction on the level.
In particular each imax guard stays enabled or stays disabled on
the entire support. Strict growth would force u(y)>c.
[PeakSpecial](PeakSpecial.v), [PeakSplit](PeakSplit.v) and
[PeakDecision](PeakDecision.v) justify the reserved winner, the
partition and the adaptive budget, even when the lower list is empty.

This also explains a failed attempt at a stronger lower bound.
Consider the full marker edit on winner zero in q and the same
edit with an additional floor G(c). At y both return c. At x
the first returns b and the second c. So a cheaper observation
can detect the edit and distinguish the extra floor at once.
[PeakDouble](PeakDouble.v) proves the simultaneous support edit
construction and [PeakSwitch](PeakSwitch.v) proves a conditional
transcript counting lemma from that attempt. Neither supplies the
missing disjointness hypothesis for this application. Neither is
needed by the optimum proof.

## Escape with and without adaptivity

[SignalRoute.exact](SignalRoute.v) assumes u(0)=0. Escape holds
exactly when at least one of these tests succeeds.

* Some nonsignal coordinate i has u(eᵢ)=0, with eᵢ its unit vector.
* Choose one outside coordinate at one, or all markers at one.
  Leave every other nonsignal coordinate at zero. Let M be the value
  of u at signal zero on that line. At signal M+1 the value is ≤ M.

All lines can share a ceiling obtained by reading u on the all-ones
valuation. When the signal alone costs something it must be paid
everywhere and only nonsignal axes need testing. If it is free,
a free outside axis is already detected on its line.
[SignalRouteFast.cost](SignalRouteFast.v) takes h+k+3 probes beyond
the origin. [SignalRouteFaces](SignalRouteFaces.v) also distinguishes
escape with missing markers from escape on full-marker valuations.

For h ≥ 2 the adaptive cost of escape given the zero origin is at
least h+k+2, attained when k=0. [SignalRouteLower](SignalRouteLower.v)
puts a delayed price above the heights on the whole transcript of an
unpriced input. The first disagreement reveals none of h independent
marker deletions or k+1 line deletions. They require separate probes.

A finite fixed list cannot do this for arbitrary u. For U ≥ 3 put H
at least as high as every listed signal. Write N for the maximum
over nonsignal coordinates. Compare

    free    = max(N, imax(t,o), G(H))
    charged = max(free, G(t)).

They have the **same depth**, agree on the list and attain every
numerical rank. Only free escapes. The full-marker line exposes
the difference once t grows beyond the hidden price.
[PeakStatic.pair](PeakStatic.v) quantifies over all finite lists,
regardless of the heights chosen before any oracle answers.
Giving the depth explicitly before choosing the list would change
the model.

[PeakStaticTwo.boundary](PeakStaticTwo.v) shows exactly one exception
for total collapse, h=1 and k=0. [PeakStaticCost](PeakStaticCost.v)
proves the optimum is three fixed queries versus two adaptive.
Read u([1,4]) first. If it is below four, test the origin for zero.
Otherwise test u([1]) for zero. The exception concerns total collapse.
Escape alone still has no uniform finite fixed list there.

## Unknown output and the combined lower bound

Now keep r public and let the output be arbitrary. Define

    E = 2·(2^h−1)·(2^k−1) + 2^h−2.

At cut b the exact cost is E when h ≥ 2 by
[OutputExact](OutputExact.v). There is one maximal test per eligible
support. When o=0 the signal may be clipped to b+1 for this test.
With h=1 the marker-free, outside-free case is no longer dominated
by a nonempty proper marker support. [OutputOne](OutputOne.v) proves
the exact cost E+1.

Finally hide **both** levels and count every call to either oracle.
Let A be [MarkerSplit.charge](MarkerSplit.v), so the lower-cut input
test costs A+1. [OutputLower.both](OutputLower.v) gives the
unrestricted lower bound **A+E+3** for total collapse at width U.
The path must detect A input price edits, the independent floor
deletion and E output edits. Two extra queries are forced by variants
which raise the input at zero or remove the output signal. The argument
uses [OutputBudget](OutputBudget.v) to account for the last edited
path even when later probes depend on earlier answers.

At h=9 and k=7 this gives 1,107,978 + 130,304 + 3 = **1,238,285**.
The stronger two-oracle bound cannot be applied to the public-v model.

[OutputOptimum.optimum](OutputOptimum.v) matches this count with
a fixed schedule for h ≥ 2 under [this promise](OutputPromise.v).
Allow the reference pair (r,v). Also allow arbitrary scoped a,z with
the following pointwise inequalities and choices.

    a ≤ r ≤ a+c,    r>0 implies a>0,    z ≤ r+1
    input  ∈ { a, max(1,a) }
    output ∈ { max(v,z), max(b,r,z) }

Both choices can vary independently. This is a theorem on the given
promise. The unrestricted two-oracle upper bound is still open.

## Independent experiments

Run `node indexed/peak.mjs --check`, `node indexed/output.mjs --check`
and `node indexed/signalroute.mjs --check` from the lean4lean directory.

* The 28 peak splits cover 359,415 valuations and 9,503 individual
  witnesses. The additional syntax sample has 44,280 cases. Among
  25,416 passing the numerical test, 1,488 had no sampled escape.
  Neither intermediate finite spectrum occurred in that syntax sample.
  The adaptive procedure agreed with the box test on all these cases
  and twelve controls. Together with 30 full-marker examples, 34 paths
  reached the last query and exhausted the exact budget.
* The output controls visit 159,539 rows and solve three small paired
  games and six output-only games with 872 memoized states.
* The route controls examine 472,536 supports and 12,600 delayed-price
  probes. Positive-origin inputs are excluded from the route criterion.

These are finite checks. The unbounded claims above use the Rocq
proofs and [paired kernel replays](REPLAY.md).
