# Exact total-collapse costs at shallow depth

Let U = h+k+1, with h marker coordinates, k outside coordinates and
one signal. Either count can vanish. For the [public marker
output](PEAK.md), assume a known successor depth bound D ≤ U on
the scoped LeanPort input u. One probe at any list x of natural
numbers returns u(x). We count worst-case probes, with unrestricted
local computation.

| Split | Adaptive | Fixed list, D = 0 | Fixed list, 1 ≤ D ≤ U |
|---|---:|---:|---:|
| h = 0 | U | U | U |
| h = 1 or (h > 1 and k = 0) | U | U+k | U+k+1 |
| h > 1 and k > 0 | U+1 | U+k | U+k+1 |

[FlatCost.optimal](FlatCost.v) and [FlatFixed.optimal](FlatFixed.v)
give both directions for every budget. Their `exact` theorems give the
same optima if the depth is promised to equal D. The padding term
max(u, imax(D, 0)) preserves all prices and attains depth D.
For h=9, k=7 the three entries are **18, 24 and 25**.
These results settle the shallow row of the [ceiling study](DEPTH.md).
They concern `PeakMachine.total` in one family of environments.

## When to spend a probe on zero

[DepthSmall.shallow](DepthSmall.v) reduces the decision to zero at
the origin and either a zero price on an ordinary unit vector or a
constant signal line. Ordinary coordinates are all those except the
signal. Each line fixes one outside coordinate or all markers at one,
the other ordinary coordinates at zero. At height q = D+2 the answer
is below q exactly on constant lines. A smaller height D+1 fails
even when every line is constant. With h > 0 and p the maximum of
ordinary coordinates, take u = imax(p+D, p). All line prices equal
D+1, the origin is free and every ordinary axis costs D+1.

The fixed strategy asks about the ordinary axes and all k+1 lines.
Depth zero guarantees zero at the origin. At positive depth ask for
it separately. **With no markers, test all U unit vectors at any
depth.** The all-marker line is then the signal axis itself. A free
signal axis suffices for every cut. [FlatZero](FlatZero.v) proves
the optimum U in both models for every bound, every exact depth and
even with no depth information.

The adaptive strategy can use q = U+2 throughout the shallow range.
If h,k > 0, start with the signal unit vector. A positive answer
leaves just the ordinary axes to check. A zero answer guarantees
zero at the origin and makes any free outside axis imply a constant
line. Test the markers and the lines. For one marker, the marker
test too is redundant since this axis and the signal span the
all-marker line. When k = 0 and h > 0, start with that line, then
check just the origin if constant, or just the markers otherwise.
See [FlatUpper](FlatUpper.v).

## Why a single adaptive transcript may undercount

[FlatLoud](FlatLoud.v) uses the maximum of all U coordinates as a
negative input. For each ordinary coordinate i, gate that maximum
by the maximum of all coordinates except i using imax. The result
is positive and differs only on the pure i axis. Another positive
edit keeps p but allows the signal to raise it only if some ordinary
coordinate other than the first outside one is positive. For k = 0
the edit is just p. This forces a separate positive-signal probe.
Together these edits require U probes.

[FlatQuiet](FlatQuiet.v) uses a second negative input for h > 0.
The signal can raise p only if some outside coordinate is lit or
all markers are lit. Deleting each of the k+1 conditions separately
forces probes on which exactly that condition holds and the signal
exceeds p. Muting each marker i by an imax gate on the other
ordinary coordinates forces h more probes when h > 1. The latter
must have just that marker lit among ordinary coordinates. These
U demands are mutually exclusive.

Suppose h > 1 and k > 0. If both negative runs ask the same
questions, the first run's pure outside probe is wasted on the
second. Otherwise consider a shared probe where the answers first
diverge. The signal must exceed p and every enabling condition must
fail. To serve any demand of the first run, only the first outside
coordinate could be lit among ordinary coordinates. Since that
would enable the signal, p must vanish. The probe then serves no
demand of the second run. [FlatFork.lower](FlatFork.v) makes this
argument for arbitrary deterministic machines, already at depth zero.

For fixed lists, [FlatList](FlatList.v) combines the ordinary pure
axes of the first run with the k+1 line deletions of the second,
giving U+k when h > 0. Each requires some ordinary coordinate lit.
At D ≥ 1, comparing p with max(p,1) forces a probe with all ordinary
coordinates zero. [FlatPrice](FlatPrice.v) adds that unit to the
lower bound. [FlatScan](FlatScan.v) builds the matching fixed lists.

## Independent finite controls

Run `node flat.mjs --check`. The checker scans Cartesian valuation
grids with values 0 through U+3 plus 2^18. It looks for every cut
through U+2 and a gap greater than U+2 by direct public-output
evaluation. Across widths 1 through 4, all 10 splits and 40 depth
ceilings, both strategies agree with this scan on 2,912 cases
including 924 positives. At D=0 and D=1 it also minimizes decision
tree height over grid partitions of the adversarial inputs and solves
minimum set cover on opposite pairs for fixed lists. All 20 finite
optima in each model agree with the table. The [height checks](SIGNAL-HEIGHT.md)
repeat the optimization under a coordinate cap at all 40 ceilings.
These controls use a
finite sample of inputs and probes. The unbounded valuation and
input quantifiers are handled by the Rocq proofs above.
