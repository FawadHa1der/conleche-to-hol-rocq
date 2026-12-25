# A sixteen-query saving for adaptive observers

Consider total collapse for the [marker family](SIMULTANEOUS.md).
The unknown input is a well-scoped LeanPort universe level. A query
returns its exact natural value at a valuation. Height bounds the
largest coordinate supplied. In the width-four case write the
coordinates in order as marker x, outside y and z, signal t.

## Exact answer at one marker and two outside coordinates

[TwinExact.jump and gap](TwinExact.v) give the following minima.

| Successor depth D | Fixed probes | Adaptive probes | Minimum height |
|---|---:|---:|---:|
| 5 | 14 | 13 | 7 |
| 6 or greater | **29** | **13** | D+2 |

The new result is the second row. It holds for a depth ceiling, an
exact-depth promise and any promise in between. At height H and
count n the fixed list exists exactly when n≥29 and H≥D+2. An adaptive
machine exists exactly when n≥13 and H≥D+2. The upper bound attains
both minima together. The lower bound on count allows probes of
arbitrary height. Depth padding transfers the necessity result to
the exact promise. The adaptive side uses the earlier
[simultaneous theorem](JointBoth.v).

### Why 29 are necessary

[TwoLower.lower](TwoLower.v) partitions the actual query list using
only its first three coordinates. Every charge comes from hidden
inputs with **different total-collapse answers**.

* **Four** on y=z=0. [TwinMarker](TwinMarker.v) separates the
  origin, marker price, high marker winner and delayed marker line.
* **Five each** on x=z=0 with y positive, and on its mirror image.
  For the y face [TwoSide](TwoSide.v) forces two probes at t=0
  on opposite sides of y=4, one with 0<t<y, one with y≤t≤3,
  and one with t>max(y,6). These are disjoint.
* **Fifteen** with at least two of x,y,z positive.
  [TwoMixed](TwoMixed.v) uses five ordinary winner tickets with
  y,z active and x absent. Ten further high winners have x and
  exactly one outside coordinate active. The other outside line
  remains free at price seven. Its presence supplies escape without
  settling the high cut at six. A shield keeps the winner edits
  invisible on that line.

### How the list shares work

[TwinRows.probes](TwinRows.v) is the actual list. The key identity
[TwinProbe.shift](TwinProbe.v) applies to every level, including
nested imax. Take a target X and two probes P,Y. Each coordinate
either stays fixed or has 0<Pᵢ≤Xᵢ and Yᵢ=Xᵢ+d. Then

    u(X) ≤ b    iff    u(P) ≤ b and u(Y) ≤ b+d.

Zero patterns are invariant throughout the move, so imax takes the
same branch. On a singleton outside face the binary support price
can expose a constant that the shifted winner alone would hide.
The delayed signal line can simultaneously be a shifted low winner,
a shifted high winner and the escape test. [TwinUpper](TwinUpper.v)
combines those tests and the two outside faces.

## An arbitrary-width low-probe theorem

[OutsideLow.required](OutsideLow.v) applies to every h>0 and D≥U+2
where U=h+k+1. For each ordinary exterior ticket (w,i), every
successful fixed list must contain a probe r satisfying

    code(U,r) = w
    peak(U,r) + weight(w) ≤ U+1.

The mask w activates an outside coordinate and omits a marker.
The signal may be active. The bound forces a low probe per support.
Several tickets on that support can share this probe.

[OutsideLatch.read](OutsideLatch.v) constructs two level expressions
that agree off one prescribed mask. A missing required coordinate
resets both expressions to zero. An unexpected positive coordinate
raises both to a common upper bound. On the prescribed mask the
two values are exactly the peak and its maximum with U+2.
Combine each expression with the same ordinary edited level, gating
the extra contribution on the outside coordinates. The low variant
keeps a genuine low crossing. The high variant removes every low
crossing, since any such crossing would have to be on this very
mask. The marker ray remains cheap and both levels have depth at
most U+2. This makes the two answers globally different.

## The matching high demands on each proper outside support

[OutsideHigh.required](OutsideHigh.v) uses a support w with at
least one active and one unused outside coordinate. For every
active position i it forces a query r on exactly w with i the
unique maximum and

    peak(U,r) + weight(w) ≥ U+2.

This includes supports with every marker present. Choose a spare
outside coordinate j. On its singleton line the hidden price stays
at U+3 as the signal increases. At that price the line supplies
escape but cannot witness the high cut. Gate the reference or
edited price on the maximum of the other nonsignal coordinates.
Add the same floor U+2 on every live outside face. The floor hides
all edits whose peak is too small. At the actual high winner probe,
coordinate j is zero. The earlier [repair lemma](PeakRepair.v)
gives a high crossing for the edited level. At the marker point
it has a low crossing as well. The reference variant fails the
high cut everywhere.

[OutsidePack.winners](OutsidePack.v) counts at least weight(w)
high queries on that support. Distinct winners cannot share one.
When a marker is missing, [surcharge](OutsidePack.v) counts at
least **weight(w)+1** queries there. The extra observation is the
low probe proved above. These bounds are uniform in the number
of markers, outside coordinates and the depth ceiling D≥U+2.

## Open formula and experimental checks

For h≥1, k≥2, D≥U+2 write A for `MarkerSplit.charge h k`.
A candidate general fixed count is

    N = A + h + 3 + (2^k − 2) (2^(h+1) + 2h + k − 1).

For each nonempty proper outside set, take every high winner on
the resulting supports, plus a binary probe for each support with
a missing marker. On supports using every outside coordinate keep
only ordinary winners. On the marker-only face include all marker
winners, origin, point and delayed marker line. A delayed singleton
outside line replaces the corresponding high signal winner.
The proposed list has this count by enumerating supports. Its
optimality beyond the checked case is **conjectural**.

Run `node outside.mjs` with Node 24.22.3. The deterministic
experiment compares a list decoder with independent rank-by-rank
maximization of the output under the hidden input budget. For
each support the second interpreter computes the maximum of a
constant and active coordinates plus offsets directly from the
syntax. It checks all cuts through D+1 and tests for a missing
unbounded slope. At D+1 every binary support is affordable.

| h | k | Depths | Candidate N | Levels tested | Pairs isolated |
|---:|---:|---|---:|---:|---:|
| 1 | 2 | 6, 12 | 29 | 1,280 | 40 |
| 1 | 3 | 7, 13 | 83 | 1,488 | 144 |
| 2 | 2 | 7, 13 | 78 | 1,408 | 104 |
| 3 | 2 | 8, 14 | 192 | 1,696 | 248 |
| 2 | 3 | 8, 14 | 212 | 1,920 | 360 |
| 1 | 4 | 8, 14 | 209 | 1,984 | 392 |

All 9,776 comparisons agreed. The 1,288 constructed pairs had
opposite answers and differed in exactly one reply **on the proposed
list**. The experimental low pair uses omission of a whole mask
and an extra floor on supersets. The Rocq proof uses a different
construction with one winner edit and the two expressions above.
Neither the random controls nor the isolation experiment establish
a lower bound for all possible lists.

### Next proof targets

1. Sum [OutsidePack](OutsidePack.v) over disjoint masks. For
   support using every outside coordinate and missing a marker,
   use [DeepLower.ordinary](DeepLower.v) and
   [MarkerModel.exterior](MarkerModel.v). They force a unique
   winner per ticket there. Keep every count localized to its
   mask when summing. The remaining marker-only region should pay
   h·2^(h−1)+3. Adapt [OnePack](OnePack.v) by replacing the single
   outside input with its maximum over k coordinates. Check that
   every forced marker probe still has all outside slots zero.
2. Build the matching list using [TwinProbe.shift](TwinProbe.v)
   on proper outside supports. For marker-only proper masks under
   a cheap marker point use [OneUpperCore](OneUpperCore.v)'s
   interpolation with the width generalized. For expensive points
   reuse [PeakSpectrum.partial](PeakSpectrum.v). When an expensive
   free outside line is the only escape, use [FilterBudget](FilterBudget.v)
   to discard every high candidate containing its coordinate.
   Check h=1,k=3 and h=2,k=2 against 83 and 78, respectively.

These costs concern total collapse in a query model. Admission
of the corresponding selector families is a separate question.
`full_port_complete=false` and `proof_acceptance=false`.
