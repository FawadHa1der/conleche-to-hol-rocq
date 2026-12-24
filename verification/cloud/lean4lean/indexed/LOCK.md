# Total collapse can be cheaper than numerical collapse

Fix the public [marker output](PEAK.md) v. The only hidden input is
a LeanPort level u scoped at U = h+k+1. There are h markers, k outside
coordinates and one signal. There is no bound on the depth of u.
Each query chooses an arbitrary list of natural numbers and returns
the exact value of u there. It may depend on all preceding answers.
The results count queries, with no restriction on local computation
or the size of the answers.

For every h ≥ 1, [FilterStrict.strict](FilterStrict.v) proves the
following three statements together.

* Total collapse implies numerical collapse on every scoped input.
* The maximum of all U coordinates has numerical collapse and fails
  total collapse.
* A particular machine deciding total collapse uses strictly fewer
  queries than **every** machine deciding numerical collapse.

This last comparison includes the smallest width. The separation is
at least 2^k by [FilterStrict.gap](FilterStrict.v). It uses the exact
numerical cost from [PeakExact.optimal](PeakExact.v). No assumption
that the total procedure is optimal enters the proof.

## Costs

Let a = 2^h−1, z = 2^k−1 and use the following counts.

    A = az + h(a−1)z + k(z+1)a + h(2^(h−1)−1)
    P = U·2^(U−1) − (h+2)·2^(h−1)

A counts the ordinary lower-cut winners, excluding the marker point.
P counts the higher-cut winners, excluding the signal pulse.

| Decision on an arbitrary scoped u | Lower | Upper |
|---|---:|---:|
| Numerical collapse | P+2 | P+2 |
| Total collapse, U ≥ 3 | A+3 | A+k+3 |
| Total collapse, U = 2 | 2 | 2 |

[LastTotal.bounds](LastTotal.v) improves the earlier
[GuardRaised.hidden](GuardRaised.v) lower bound by one query.
[FilterTotal.upper](FilterTotal.v) leaves a gap of k. When k=0 the
cost is now exact at every positive marker count. For h ≥ 2 this
is h(2^(h−1)−1)+3 by [LastTotal.exact](LastTotal.v).
[PeakStaticCost](PeakStaticCost.v) handles the smallest width.
At h=9 and k=7 we obtain **1,107,981 through 1,107,988** for total
collapse, compared with the previous upper bound of 1,111,317. Numerical collapse costs exactly 1,111,298.
Thus even the new upper bound saves 3,310 queries against the
numerical optimum. The two-hidden-level problem has a different
oracle and different bounds.

## Why the stronger decision can stop early

Write b = U+1 and c = U+2. A hit at n means there is some x with
u(x) ≤ n < v(x). By [FilterHit.classify](FilterHit.v), total
collapse requires zero at the origin, hits at b and c, and escape.
Given the zero origin, escape holds when a nonsignal unit vector
costs zero or some signal line is constant under u. Each line fixes
one outside coordinate at one or all markers at one, leaves the
other nonsignal coordinates at zero and varies the signal.

A zero nonsignal axis gives both hits at once. A free line with base
cost at most c gives the higher hit. This information is unavailable
when testing the numerical spectrum by itself. The machine starts
with the point p of all markers one and all other coordinates zero.

### When u(p) > b

A hit at b must have a missing marker. It lifts to c by
[PeakSpectrum.partial](PeakSpectrum.v). Read the A ordinary low
probes. They also supply two pieces of information for escape.

1. A free axis exists exactly when some observed valuation has a
   positive nonsignal coordinate and costs zero. To prove coverage,
   raise a single coordinate above b and apply the low-batch cover.
   The dominated probe must still have that coordinate positive
   since the output at the origin is at most b.
2. The largest observed answer, including u(p), bounds the base of
   every line by monotonicity. Thus one more than the largest answer
   suffices as the signal height on all k+1 lines.

[FilterReuse](FilterReuse.v) proves both facts.
[FilterHeavy](FilterHeavy.v) collects the answers in a table, tests
the origin and runs the line probes if needed. Counting p gives
1+A+1+(k+1) queries.

### When u(p) ≤ b

The lower hit is automatic. For k positive, query the signal axis.
A positive response means only a free nonsignal axis can give total
collapse. A zero response ensures origin zero and lets each outside
line subsume its own zero-axis test. Read the all-ones ceiling, then
try the k outside lines **before** spending any queries on the
marker axes or full-marker line.

If no outside line is free, only the h marker axes and the full
line remain. Either kind of success already gives the higher hit.
Otherwise stop at the first free outside line j. Query its base,
the outside unit vector. At cost at most c, accept. Above c, every
valuation using that coordinate costs too much for the higher hit.
Drop all such whole-row winners and test the remaining high probes.
This works even if a free marker axis went undetected. Such an axis
would itself imply the higher hit.

[FilterCount](FilterCount.v) counts the winners involving one fixed
coordinate. There are (U+1)·2^(U−2), counting the coordinate itself
as a possible winner and each other enabled winner separately.
[FilterBudget.room](FilterBudget.v) proves the retained batch,
including the pulse, fits in A queries **with** the base query.
[FilterHit.side_test](FilterHit.v) proves correctness.
[FilterLight.search](FilterLight.v) reserves those A queries for
either outcome of the outside search. Including p, the signal axis
and the shared ceiling gives the same A+k+3 bound. With k=0 the
marker point itself supplies the line base and no outside search
is needed.

## A third necessary probe beyond the ordinary winners

For U ≥ 3 the A ordinary price edits form a nonempty finite family.
Start with the reference r of [the marker construction](PEAK.md).
It has zero origin but no hit at b. Raise the price on the full
marker block to an unknown C ≥ c by taking the maximum with G(C).
Apply the same modification to every ordinary edit.

The raised reference still misses b. Each edited input keeps a hit
at b because the relevant support has a missing marker. That hit
lifts to c. The top line has constant value C, so the edited input
escapes too. On the other hand, shifting the input up to at least
one destroys its zero at the origin. Adding G(t) to the maximum
closes the last possible escape. [LastPrice](LastPrice.v) and
[LastSignal](LastSignal.v) prove these facts for all allowed edits.
The one-unit bound on each edit ensures outside lines still pay
their signal, and every ordinary axis costs something.

Choose C large enough to bound every signal on every **unraised**
edit transcript, a finite set even with arbitrary natural answers.
Before the first full-marker question the price has no effect.
[LastReserve.opening](LastReserve.v) transfers that first question
to the unraised transcript. Each positive path thus needs three
distinct observations outside the ordinary detection regions.

* A zero of the reference, to distinguish the shift.
* A full-marker row with signal at most C, at the first activation.
* A full-marker row with signal above C, to distinguish G(t).

Why can these requirements be added to A on a single path?
[LastPath.last](LastPath.v) selects the positive edit whose first
disagreement with the raised reference occurs latest. Its query
prefix **includes** the disagreement row. Every other edit has
already been distinguished from the reference somewhere on that
prefix. The positive path therefore contains all A disjoint
observations as well as its own three additional ones.
[LastTotal.count_rows](LastTotal.v) filters the transcript into
ordinary and reserved queries before counting. This avoids requiring
the positive and reference paths to coincide after the fork.

## Exact cost of escape under the zero-origin promise

This decision has a different domain. Here u(0)=0 is given. There
is no requirement to hit the two numerical cuts.
[EscapeExact.exact](EscapeExact.v) proves the minimum adaptive
budget for **every** h and k, including zero markers.

| Markers | k = 0 | k > 0 |
|---|---:|---:|
| h = 0 | 1 | k+1 |
| h = 1 | 2 | k+3 |
| h ≥ 2 | h+2 | h+k+3 |

With no marker the top line is the signal axis. For one marker, a
silent signal and a free marker axis imply a free top line. There
is no separate marker-axis charge in that branch. With at least two
markers and no outside slot the prior [two-probe overhead](SignalRouteLower.v)
is sharp. With outside slots, adaptivity cannot save the last query
in [SignalRouteFast](SignalRouteFast.v).

### The lower bound for k positive

Write d = h+k. For h positive, choose a toll T containing the
nonsignal maximum, an independently gated price for each marker and
a price gated by the conjunction of all markers. The prices are
ordinary numeral levels. Consider two inputs.

* The quiet input pays max(T,t) when an outside coordinate is positive
  or all markers are positive. Otherwise it pays T.
* The loud input always pays max(T,t).

Both have zero origin and fail escape. The solver may ask different
questions after their answers diverge. [EscapeLock](EscapeLock.v)
fixes each price when its feature first activates on the quiet path,
using the current signal as the price. It proves there is **one fixed
level** realizing the transcript. On every prefix, each feature that
has ever activated was active at a query with signal at most its
price. Prices on inactive features do not affect earlier answers by
[EscapePrice](EscapePrice.v).

On the quiet path, removing each route separately forces k+1
exclusive probes with signal above the toll. Opening the full-marker
gate first forces an additional low probe. If h ≥ 2, deleting each
individual marker charge forces h separate isolated-marker probes.
[EscapeQuiet](EscapeQuiet.v) proves these requirements are disjoint.
Suppose the procedure uses just that many questions. Every row
must be essential, by [EscapePack.tight](EscapePack.v).

If the two transcripts agree, the loud path requires an outside
singleton with signal zero. It serves none of the quiet requirements.
Otherwise the shared prefix contains a query y where the inputs
disagree. The signal exceeds the toll and all routes are inactive.
The only possible quiet use is an isolated marker i. With h=1
there is no such requirement. With h ≥ 2, the price lemma gives
a different shared row x with i active and signal at most the toll.
If x is also isolated at i, it can replace y, contradicting
essentiality. Otherwise neither x nor y serves any of the d
signal-zero singleton probes required on the loud path. Neither
can serve the additional signal-positive probe forced by dropping
the signal payment on the first outside line. That leaves d+3
necessary queries by [EscapeLoud](EscapeLoud.v) and
[EscapeFork](EscapeFork.v). Counting the two paths independently
would miss this shared-prefix obstruction.

## Finite controls

Run `node indexed/escapelock.mjs --check` and
`node indexed/peakfilter.mjs --check` from the lean4lean directory.
The first compares the classifiers with 11,793 finite cases across
28 splits, replays 252 online assignments as fixed prices, and checks
3,095 prefixes. A cap of 255 misses delayed examples at 256 in all
21 positive-marker splits. The second covers 52,707 enumerated
syntax cases, 10,080 seeded cases and 288 controls. Of these, 22,738
had escape without total collapse and 3,766 had numerical collapse
without total collapse. The budget checks use integer arithmetic
through width 513. These tests helped select the algorithm.
The general claims above use the linked proofs and [kernel evidence](REPLAY.md).

[The late-disagreement experiment](lastprice.mjs) runs with
`node indexed/lastprice.mjs --check`. It exercises 1,299 distinct
ordinary edits in 14 splits at three prices each. All 3,897
positive paths in the test family distinguished both their shift
and their signal charge. The latest path saw every ordinary edit.

A negative control tests replacing the low signal winner by a high
line question. Set h=k=1 and write the valuation as (m,y,t).
Compare these two scoped levels at F=0 and F=5.

    u_F = max(imax(7,m), imax(max(y+3,t+2,imax(F,t)),y))

Both have origin zero and escape on the top line. The numerical
inputs agree on the marker point, outside axis, all-ones ceiling,
the other low winners (0,3,0) and (0,2,1), and outside-line
samples (0,1,t) for t from 3 to 512. At (0,1,2) the answers are
4 and 5. Only the former gives the missing low hit. Raising that
probe loses the distinction. This control rules out that specific
substitution and gives no lower bound for other algorithms.
