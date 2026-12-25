# How many rounds does a collapse test need?

For one marker, two outside variables and successor depth at least
six, the answer changes twice. At the same optimal coordinate height
D+2 the minimum number of queries is **29 in one round, 14 in two
rounds, 13 in three rounds**. Even unrestricted adaptive trees need
13. [SideCost.hierarchy](SideCost.v) proves all four statements.

A round sends a whole list of valuations before seeing any reply
from that list. The next list may depend on the preceding replies.
The output is a Boolean decision about `PeakMachine.total` for a
well-scoped LeanPort level in [the public marker family](ATLAS.md).
The query count is the worst-case sum of list lengths. The height
is the largest allowed coordinate. [Phases](Phases.v) bounds **every**
branch, including impossible replies. It allows empty rounds.
No height bound is imposed on returned values.

Write h for the marker count, k for the number of outside variables
and U = h+k+1 including the signal variable. Let C and H₀ be
[the adaptive minimum and height](ATLAS.md). The results apply
to any promise containing all levels of depth D and no levels of
greater depth. The promise may select arbitrary shallower inputs.
[Padding](PhaseExact.v) preserves the answers on every branch.

[ManySpectrum.spectrum](ManySpectrum.v) now resolves the remaining
widths. [The general proof](MANY.md) uses symbolic guarded winner
edits, with no upper bound on k.

## What is settled

| Region | Minimum in two rounds | Minimum in three rounds |
|---|---:|---:|
| All D ≤ U, or h = 0, or k = 0 | C | C |
| D = U+1 | C | C |
| D ≥ U+2 and either h ≥ 2 or k = 1 | C | C |
| D ≥ 6, h = 1, k = 2 | C+1 = 14 | C = 13 |
| D ≥ U+2, h = 1, k ≥ 3 | C+1 | C |

All established upper bounds attain height H₀. The lower bounds
on count hold even if the height is increased. No number of
rounds can succeed below H₀. In the last row exactly C probes
fail at every height in two rounds.

* [PhaseSerial](PhaseSerial.v) turns lists into a tree. It serializes
  each batch without changing later choices and pads unused capacity.
  Thus the known tree lower bounds apply.
* [PhaseSpectrum.compression](PhaseSpectrum.v) equates existence
  of a tree with existence of a three-round protocol at the same
  budgets. It also gives two rounds with one extra query. These
  are statements about deciding total collapse. They do not simulate
  the transcripts of an arbitrary tree.
* [PhaseFrontier.spectrum](PhaseFrontier.v) gives the two-round
  equivalence off the possible exception at h=1, k≥2, D≥U+2
  and n=C. [SideCost](SideCost.v) settles k=2 within that exception.
  [ManyLoss](ManyLoss.v) and [ManySpectrum](ManySpectrum.v) settle
  every k≥2. The [fixed count](AtlasExact.v) completes the comparison.

## Constructing the batches

For a shallow input use [PhaseShallow](PhaseShallow.v). An initial
signal test selects the appropriate list of axes or delayed lines.
With multiple markers and no outside variable, test the marker line
first. [PhaseInside](PhaseInside.v) handles deep inputs without an
outside variable, including the special two-query tree at h=1.

For h,k positive and D>U put b=U+1, c=U+2, q=D+2 and let A be
[MarkerSplit.charge](MarkerSplit.v). C=A+2. A delayed line is free
if its value is below q. It then reveals its value at signal zero.

1. [PhaseDeep](PhaseDeep.v) starts with all k outside lines. The
   replies determine which of the marker price and the delayed
   marker line is useful. Read that probe in round two. In round
   three send the origin together with the remaining tests.
   Asking both marker probes up front saves one round at cost A+3.
2. With k=1, [PairOne](PairOne.v) reads both delayed lines first.
   With h≥2, [PairTwo](PairTwo.v) reads all k+1 delayed lines
   first. A cheap free line leaves only the origin to check.
   With no free line test the ordinary axes. For a free but costly
   marker use the earlier line answers to compress the low tests.
   If only an expensive outside line is free, every support
   containing that outside variable fails the low test. Keep the
   high winners on the remaining supports and ask one binary test
   per remaining mask. [PairTwoBudget.room](PairTwoBudget.v)
   pays for both prices when h≥2. Its checked one-marker example
   shows why that particular count argument cannot simply be reused.
3. At D=U+1, a free outside line costing more than b has value
   exactly c. It already pays for the high test. Its own low
   singleton cannot succeed by monotonicity. [PhaseCut](PhaseCut.v)
   removes that singleton and spends the saved query on the marker
   price. [PhaseBoundary](PhaseBoundary.v) proves the resulting
   two-round protocol optimal for every positive split.

## Why two rounds sometimes lose

Two families of negative results narrow the possible first lists.

[PhasePriceExact.rectangle](PhasePriceExact.v) proves that requiring
the marker price in round one costs exactly A+3 for every positive
deep split. More generally [PhasePrice.forced](PhasePrice.v) uses
the ridge wall and a positive repair with enough common answers to
show that a full-marker first probe with signal no larger than its
wall value requires A+3 on an actual path. The proof uses a second
rival that blocks the signal and a third that changes the origin.
This strengthens the [proper-prefix obstruction](PhaseBarrier.v).

For h=1, D≥U+2 and budget A+2,
[PhaseFrontier.restrictions](PhaseFrontier.v) gives further constraints.
For each outside coordinate j, at most two first probes can either
activate j or activate an outside coordinate at a low enough
peak-plus-weight. The two conditions are counted as a union.
The first reply list must distinguish the
[hard inputs](PairForce.v) indexed by j. At most one outside
coordinate can go untouched. See [the count](PairForceCount.v),
[the first-list bound](PairForceFirst.v), [distinct transcripts](PairForceDistinct.v),
[injectivity](PairForceInjective.v) and [coverage](PairForceCover.v).
These necessary conditions alone do not force the extra query.

## The 14-query lower bound at width four

Use coordinates M,Y,Z,T for marker, two outside variables and signal.
Suppose a two-round solution uses at most 13 queries. By
[SideAllowed](SideAllowed.v), a first query with M positive must
have Y=Z=0 and T greater than max(6,M+2). Queries with M zero are
unrestricted by this particular condition.

[SideFamily](SideFamily.v) constructs two orientations of fourteen
pairs of actual levels, exchanging Y and Z. In either orientation
each pair has opposite collapse outcomes. The witnesses have
depth at most six. Classification uses the previously proved decoder
on the concrete levels. The same witnesses can be padded to any
larger depth without changing any answers.

For each orientation fix a reference level. Keep the pairs on
which **both** first answer lists equal the reference list.
Two facts suffice.

* An arbitrary single query separates at most one pair **within**
  either orientation.
* A permitted first query removes at most two pairs **in total**
  over both orientations. A pair counts as removed if even one
  member departs from its reference on this query.

If the first list has r entries then at least 28−2r pairs survive
in total. One reference branch retains at least 14−r pairs. These
all use the same second list. Each requires a distinction and
each second query can supply only one. Hence the total is at least
14, a contradiction. [SidePack](SidePack.v) and
[SideWeight](SideWeight.v) count this argument without assuming
the two references give different replies or that queries are
distinct. The lower bound covers arbitrary first lists.

### Why the finite check covers unbounded probes

[SideCost.capacity](SideCost.v) proves both facts for every list
of natural numbers. [SideMove](SideMove.v) first reduces it to
four coordinates, padding by zero. If both outside variables are
positive, [SideTall](SideTall.v) proves the two members and their
reference all equal six plus the maximum coordinate.

Otherwise sort the other three coordinates with zero. Replace
each successive gap by its minimum with seven. A depth-six level
can only return a coordinate or zero plus an offset from zero to
six. [SideShrink](SideShrink.v) proves that closing the excess
space preserves the order and ties of all such values.
[SideTransfer](SideTransfer.v) proves that evaluation commutes
with the transformation, including the zero test in imax.
The first-probe restriction also transfers.

[SideGrid.computed](SideGrid.v) checks the remaining 8³ × 6 × 2
list entries by Rocq evaluation. Repeated entries from ties are
harmless. [SideCost.lower](SideCost.v) combines the result with
the two reference branches. This is a proof for all natural
coordinates. It does not assume the height-eight grid exhaustive.

## Earlier experiments and original conjecture

From this directory run

```sh
node two-batches.mjs
node hard-sides.mjs
node many-sides.mjs
```

The first reruns the 15,000 one-outside trials including the
counterexample controls. [hard-sides.mjs](hard-sides.mjs) checks
80,775 representatives, including all 6,561 height-eight rows.
The initial three-ray experiment found eleven obligations.
The final fourteen-pair family leaves twelve on the reference branch
after those particular probes. The stronger count of fifteen for
that specific strategy is an experimental observation here.

[The larger experiment](many-sides.mjs) builds a shared expression
graph for the witnesses. It varies k, retains the two distinguished
outside variables Y and Z, and fixes the other outside coordinates
under the exchange. For each trial it tests all rows in the stated
box, the two packing inequalities and the finite crossing cuts.

| k | Height | Pairs per orientation | Rows | First rows allowed | Largest joint loss |
|---:|---:|---:|---:|---:|---:|
| 2 | 8 | 14 | 6,561 | 738 | 2 |
| 3 | 9 | 34 | 100,000 | 10,011 | 2 |
| 4 | 10 | 82 | 1,771,561 | 161,064 | 2 |

The remaining text records the formulation before the symbolic
solution. [MANY](MANY.md) explains the change to the construction.

**Conjecture, now proved.** For every k≥3, h=1, D≥U+2, two rounds need
A+3 = (k+1)·2^k+2 queries. The finite boxes alone cannot prove it.

Keep all supports omitting Y that contain another outside coordinate
and add the singleton M. The number of winners is A−2 by
[PairForceCount.narrow](PairForceCount.v). Add five distinctions
for the origin, marker price, signal release at M, low Z and low TZ.
The last two use the same distinguished Z in that orientation.
Strict extensions involving Y and a positive nonsignal coordinate
are masked by high imax guards. The case with only Y and signal
must stay free. Preserve the order of nesting so partial gates
cannot leak T there.

Next prove symbolic bounds on the distinguishing supports and the
losses for this family. A useful initial target is to show that any
first probe with M zero, Y zero and Z positive can remove at most
two pairs, and none in the swapped orientation when another outside
variable is active. Generalize the battery size in
[SideWeight.fourteen](SideWeight.v) and use [PhasePrice.forced](PhasePrice.v)
to handle M positive. The checked k=2 case and the larger experiments
have different scopes.

[A symbolic proof proposal](SIDE-CONJECTURE.md) spells out the proposed
normal form, witness offsets and separate loss cases for arbitrary k.
