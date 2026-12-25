# The exact cost with one outside coordinate

At width three, a fixed list needs **six** probes at depth four
and **eight** at depth five. At both depths the adaptive minimum
is five. The gap continues to grow with the number of markers,
even when there is only one outside coordinate.

## The theorem

Use the [public marker problem](SIMULTANEOUS.md) with h positive
markers, **one** outside coordinate y, one signal t and width U=h+2.
Write A for `MarkerSplit.charge h 1`. A probe asks for the exact
value of a hidden well-scoped LeanPort level at a list of naturals.
Height bounds coordinates supplied. The required answer is total
collapse in the specified family, `PeakMachine.total`.

| Successor depth D | Minimum fixed count | Minimum adaptive count | Minimum height |
|---|---:|---:|---:|
| 0 | U+1 | U if h=1, otherwise U+1 | 2 |
| 1 through U | U+2 | U if h=1, otherwise U+1 | D+2 |
| U+1 | A+3 | A+2 | D+2 |
| U+2 or greater | **A+h+4** | A+2 | D+2 |

The last row follows from [OneExact.optimal and exact](OneExact.v).
One list attains both minima for the fixed model, and larger count
and height budgets work. Both the exact-depth and depth-ceiling
promises have that same feasible region. The earlier rows follow from
[JointFlatList](JointFlatList.v) and [DeepEdge](DeepEdge.v).
A count lower bound alone does not imply attainability at the
minimum height.

## Why an additional h+1 probes appear

Let b=U+1, c=U+2 and q=D+2. The earlier strategy at D=b recovered
two low winner tests from two high probes. A gated constant at c can
hide their replies once D reaches c. [DeepSide.next_depth](DeepSide.v)
demonstrated a local price failure. The new lower bound separates
levels with **different total-collapse answers**.

* [OneBox](OneBox.v) gives the constructions a common free outside
  line. Its price is either c or c+1. In the latter case the line
  ensures escape but cannot supply the high cut.
* [OnePrice](OnePrice.v) forces a query with every marker on and
  maximum marker value at most one. It uses a gated increase that
  removes the low cut. The query cannot also distinguish the delayed
  marker line.
* [OneHigh](OneHigh.v) forces h more full-marker queries. For each
  marker i, edit its ordinary winner on the all-true mask. Only a
  unique maximum at i changes that reference. The common floor
  masks every change at maximum one. A positive signal restores
  the reference on the full mask, so the distinction requires
  signal zero. [OneExact.many](OneExact.v) packs these disjoint
  demands with the preceding price query.
* [OneSide](OneSide.v) forces two distinct probes with markers
  off and t ≥ y > 0. One distinguishes a low cut, the other a
  delayed outside line. [OnePack](OnePack.v) shows that only a
  single ordinary winner ticket can be covered in that region.
  The remaining A−1 ordinary tickets, the origin test, the high
  marker line, the two side probes and the h+1 marker probes
  account for A+h+4.

## The matching list

[OneUpper](OneUpper.v) uses the origin, both lines at q, the full
ordinary batch of A+1 probes including the marker point p, and h
low-cut probes with full marker support, one for each possible
winner. The extra probes have a low-cut interpretation even though
their purpose is to determine the high cut.

[OneUpperCore](OneUpperCore.v) explains why the list is sufficient.
If p costs more than b, an ordinary low hit lifts to a high hit.
If p is cheap, the binary point on every marker-only support is
cheap by monotonicity. On each such support interpolation allows
the adjacent low and high winner tests to be read from the low
probe. Proper marker supports already occur in the ordinary batch.
The difficult case is a charged marker line with an expensive
free outside line. An expensive outside coordinate cannot occur
in a successful high witness, leaving only marker supports once
the signal possibility is excluded.

## Width three as a separate check

[SoloExact](SoloExact.v) has a second proof for h=1. For D≥5 the
eight probes in [SoloUpper](SoloUpper.v), with omitted entries zero,
are

    [], [1], [0,3], [0,1,2], [0,2,1], [1,0,q], [0,1,q], [4].

[SoloMarker](SoloMarker.v) separates the full-marker price, the
high marker winner and the delayed line. [SoloOutside](SoloOutside.v)
forces four probes on x=0, y>0, spanning t=0, 0<t<y,
y≤t≤2, and t>max(y,5). The origin test supplies the eighth.
These formal proofs use the common earlier infrastructure.
They do not assume the generalized count theorem.

## What remains open

For k≥2 an expensive free line can exclude its own coordinate
while leaving another outside coordinate usable. That breaks the
reduction to marker-only support. Try h=1,k=2 at D=6. Preserve
the expensive line on one outside coordinate and vary a masked
winner on the other. Distinguish global answers before counting
any extra demand. A difference in a component price can disappear
in the total predicate.

This analysis concerns query access to a hidden level. It supplies
no proof of admission for a bad selector family.
`full_port_complete=false` and `proof_acceptance=false`.
