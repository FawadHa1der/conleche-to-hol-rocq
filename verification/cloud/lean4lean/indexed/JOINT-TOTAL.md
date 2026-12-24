# Paying for regularity and total collapse on the same transcript

A single recursor row u → v has U ≥ 1 parameters. Both expressions
are well scoped. Their syntax, successor depths and origin values
are unknown. A query evaluates either expression on a valuation and
returns one natural number.

[JointTotalExact.cost](JointTotalExact.v) determines the minimum
cost of deciding the following **conjunction**.

1. Some scoped imax-free expression agrees with v on every valuation.
2. The one-row declarative world exhibits total collapse.

There is no regularity promise. A negative result could mean either
failure. The procedure is silent about collapse alone on irregular
outputs. [A concrete counterexample](BOTH-TOTAL.md) shows that an
irregular output can still collapse.

The bounds allow arbitrary deterministic adaptation of side and
valuation. Height H(c) limits every coordinate on each actual
transcript whose output origin is c = v(0), even if the machine
never asks for c. A machine exists exactly when both the call
budget and every H(c) meet the respective minima.

| Arity | Calls | Height H(c) |
|---|---:|---:|
| 1 | 4 | c + 1 |
| U ≥ 2 | 2U + 3 | c + 2 |

Both minima hold simultaneously. No uniform finite coordinate bound
works. The model permits extra coordinates and missing coordinates,
with missing entries read as zero. The Rocq statements use k for
the predecessor of U.

## Sharing high samples

For U ≥ 2, [JointTotalUpper.inspect](JointTotalUpper.v) measures
the output origin, every output singleton axis at height c + 2,
every input singleton axis at height one, and the two output
boards from [depth-free recognition](UNARY.md). The boards decide
regularity.

A live output coordinate dominates its own value everywhere.
An inactive coordinate gives c along its entire singleton axis.
Hence each high-axis reply already tells us whether that coordinate
is live. If the boards pass, [the one-row criterion](BOTH-TOTAL.md)
gives total collapse exactly when some live coordinate has input
reply zero. No extra output evaluations are needed.

## Why the two costs add

Write M for the maximum of the parameters. On the fixed reference
output F = max(1 + x₀, M), every parameter is live. The input M
prevents collapse. Masking any single parameter i by replacing M
with imax(xᵢ, maximum of the other parameters) gives a positive
instance. A solver must probe every singleton support on the input
side to distinguish those cases. Following the alternative for
the last such probe forces **at least U input calls on a positive
transcript**. [JointTotal.last](JointTotal.v) proves this even when
output questions are interleaved.

Keep that input fixed and vary the output. The U + 3 alternatives
from [the recognition lower bound](HIDDEN.md) all fail regularity.
Their regions of disagreement with F are disjoint. Every alternative
must be detected on the output side of the same positive transcript.
An input answer cannot distinguish any of those alternatives.
[JointTotalLower.lower](JointTotalLower.v) counts the filtered
output queries and adds their cost to the input charge.

For height, fix input zero. Compare c + y with its maximum with
imax(x,y) on distinct coordinates. The former is regular and
collapses. The latter fails regularity. Disagreement requires
y positive and x > c + y, hence height at least c + 2.

## Why one parameter saves a call

[JointTotalUnary](JointTotalUnary.v) asks u at one, v at zero and
v at one. Write a = v(1). Only one further output sample is needed.

* If a ≤ c, the [unary recognition criterion](UNARY.md) already
  guarantees regularity. Ask v at c + 1 to test liveness.
* If a > c, the rise already guarantees liveness. For c > 0,
  ask v at two. Regularity requires a = c + 1 and v(2) > a.
  For c = 0 the only acceptable rise is a = 1. Liveness then
  forces v(2) ≥ 2, so repeating the unit probe suffices.

In either case the input unit answer must also be zero. For a
matching lower bound, use output 1 + x on a positive instance.
The input side requires at least one call. Each of three irregular
outputs can be distinguished from 1 + x only in its own region.

| Irregular output | Region of disagreement |
|---|---|
| imax(1 + x, x) | x = 0 |
| max(1 + x, imax(3,x)) | x = 1 |
| max(1, imax(2,x)) | x ≥ 2 |

This forces three output calls on that same transcript. With
input zero, the constant c and max(c,x) force height c + 1.

## Scope and next question

These are numerical oracle bounds for declarative selector collapse.
No admission history or full-port correspondence follows. The
[multiple-row algorithm](BLIND-ROW.md) still charges up to 2U + 4
per row for one selector decision. The extra origin query is used
to compute the shared frontier. A next test is whether multiple
rows can force that additional cost on the same transcripts as
regularity, or whether a joint strategy can skip some origins.
