# Which expansion counts can a checked binary table realize?

A table admitted from empty with n declarations and at most two
calls in each recognized forwarding body has at most 2^n−1
expansions from a single starting name. **Many smaller counts are impossible.** Three rows can
realize seven expansions but cannot realize six. Even with different
domains, assumptions, unrecognized declarations and early stops,
the exact set is determined by an elementary addition problem.

## Exact spectrum

Start an addition chain at 1. Each subsequent entry is the sum of
two earlier entries, allowing the same entry twice. Use strictly
increasing entries and count additions, excluding the initial 1.

**[Spectrum.classical](Spectrum.v).** There exists a public batch
admitted from empty with exactly n declarations and a singleton
head decision of length d under the binary cap if and only if d+1
has an addition chain of at most n additions.

The binary cap applies only to recognized first-visible forwarders.
The cost counts the steps of [named forwarding](../link/README.md)
before the argument is released or expansion stops. It excludes
local beta evaluation, type checking, and any reduction needed at
an outside head. At d=0 even an absent name qualifies. No extra
grammar constraint is imposed on the entire batch.

* [Necessary](Necessary.v) assigns weight d+1 to a name. An
  unrecognized or held name has weight 1. An identity has weight
  2. A unary body adds one to its operand weight. An exposing
  first call in a binary body permits adding both weights. If
  that call blocks, add one to its weight and ignore the second
  call. Chronology makes both inputs available. One duplicate-free
  circuit covers all names simultaneously, with at most one new
  addition per row.
* [Generate](Generate.v) represents the unit by the empty word and
  each actual sum by a fresh row calling zero, one or two previous
  names. Repeated operands are allowed. A chain shorter than the row
  budget can be padded. The constructed batch passes public admission
  at fuel three. Positive counts release the payload. For zero the
  construction uses an absent name.
* [Normal](Normal.v) inserts each sum above its operands, merges
  equal values and drops the part beyond the requested output.
  Lists are newest first, hence the relation StronglySorted gt.
  [Search](Search.v) proves the corresponding finite decision
  procedure correct. Each remaining step permits at most a doubling.
  Rounded halves of the target give necessary lower bounds. Both
  operands are scanned in descending order with early stopping.
* [Spectrum.simultaneous](Spectrum.v) covers an arbitrary predicate
  of requested counts. One admitted table suffices exactly when one
  increasing chain within the budget contains **all** the requested
  weights. Other weights are allowed. The proof even handles an
  empty target family. It does not follow from constructing a
  different table for each count.

## Transfer to typed identities

[Typed.generate](Typed.v) and [Realize.characterize](Realize.v)
strengthen the positive direction. Every positive reachable count
has **one graph, one query register and one expansion trace**
working for every arrow tree b. Each row is an endomorphism of D b,
with type D (D b). The closed identity argument and resulting
call have type D b.
The proof supplies a certified environment, a VHasType derivation
and a ComposeEquation.trace with d paired delta and beta steps.
It identifies the scanner length with the indexed pay function.
For leaf zero both the batch and call check pass at fuel two.
For each other b, success of the two checks at common fuel f is
equivalent to ComposePublic.charge ≤ f.

Realize.execution gives the evaluator method result at every mode
and fuel. Success requires sufficient depth fuel and d strictly
below that mode's round limit. The returned expression is the
identity. Realize.simultaneous gives a shared graph for **every**
jointly attainable family of positive costs. This is a realization
theorem. It neither types arbitrary payloads nor places a universal
type in a well-formed Lean environment.

## Peaks, gaps and policy disagreement

For arbitrary maximum arity k and query length m,
[Double.spectrum](../link/Double.v) gives the optimal bound
m times P(k,n), where P(k,0)=0 and P(k,n+1)=1+k·P(k,n).
The construction passes admission at fuel three for every k, n
and m. For k=0 the nonempty-table peak per starting name is 1.
For k=1 it is n. For k≥2 it is (k^n−1)/(k−1).

[Rigid.extremal](../link/Rigid.v) identifies the singleton equality
case for positive k and a nonempty chronological table. The newest
name repeats its immediate predecessor k times, and each predecessor
does the same down to the oldest identity. There is no residual.
This forces the visible call words, leaving types, hints and binder
syntax free.

In the binary case [Gap](Gap.v) and Spectrum.second prove that
for n≥2 the second largest count is exactly 3·2^(n−2)−1. In the
last addition two unequal operands cannot both use the newest
register. Equal operands double a value subject to the preceding
gap. Doubling up to 2^(n−2) and then forming twice and three
times that weight attains the second peak.

| Rows | Second largest d | Largest d | Round limit inside the gap |
|---:|---:|---:|---:|
| 17 | 98,303 | 131,071 | 100,000 normal |
| 20 | 786,431 | 1,048,575 | 1,000,000 eager |

[Cliff.difference](Cliff.v) works for any raw finite forwarding
path to an exposed local program. Success at some eager fuel
and failure at all normal fuels occur exactly when the erased
source weak-head halts and 100,000 ≤ d < 1,000,000.
[Separation.minimum](Separation.v) proves that **17 rows** are
necessary and sufficient for such a disagreement under public
admission, binary fan-out and a singleton start. The lower bound
requires the singleton to expose its argument by forwarding,
with a decision ending in the empty word. That argument can be
any local program of the form body t. The theorem does not bound
disagreements inside a live outside head. The upper
bound already holds with a family of closed typed identities.
Separation.unique forces the maximal call pattern at 17 rows.
This measures rows, while [the earlier neutral bound](../NEUTRAL.md)
charges for calls and residuals as well.

## Hitting a budget exactly

A table can jump over a limit with fewer rows than it takes to
land exactly on that limit. The two neighboring costs differ by
one forwarding round. The first column here is an expansion count.

| d | Target weight | Minimum rows | Interpretation |
|---:|---:|---:|---|
| 99,999 | 100,000 | 20 | Last count leaving normal room |
| 100,000 | 100,001 | 20 | First count exhausting normal rounds |
| 999,999 | 1,000,000 | 23 | Last count leaving eager room |
| 1,000,000 | 1,000,001 | 24 | First count exhausting eager rounds |

[Certificate](Certificate.v) verifies short positive chains.
[Lower](Lower.v) checks exhaustive negative decisions for 19 and
22 additions. Its normal result is exact. Its initial eager result
leaves one question about 23 additions for weight 1,000,001.

The arithmetic refinement uses a special feature of this last
weight. It is divisible by none of 2, 3 and 5. If the current
largest register is M, any such target reached within one, two,
three or four additions is at most 2M, 3M, 5M or 9M respectively.
For example, the last two operands in a three-step output above
5M would force either doubling or tripling a previous register.
[Four](Four.v) checks the arithmetic implications and
[Envelope](Envelope.v) bounds every successful continuation.
For k≥4 the bound becomes 9·2^(k−4)·M. [Odd](Odd.v) shows that
pruning by these ceiling quotients cannot discard a successful
search when the bounds apply. [Optimum](Optimum.v) discharges
the premise at the requested weight.

[Trio](Trio.v) replaces the last two additions by a search for one,
two or three existing registers with the required sum. The only
way two gates could require four original operands is to use the
newest sum twice, producing an even target. When scanning the
operands in descending order, the largest one must be at least a
third of the target. [Quick](Quick.v) proves that a negative result
of this accelerated test excludes every candidate left by the
sharper bounds. [Verified](Verified.v) checks the remaining finite
exclusion. Its generic arithmetic
conclusion combines with Spectrum.exact at d=1,000,000. The
positive realization and its actual evaluator behavior follow
from Realize.characterize.

## One table for all four boundaries

[Shared.boundaries](Shared.v) proves that a single increasing
chain covering all four weights takes **at least 26 additions**,
and 26 suffice. The first weight requires 20 additions. The
second, 100,001, must occur strictly later. Even three further
doublings reach only 800,008, so at least four more additions are
needed before reaching 1,000,000. Its successor takes another one.

For a matching construction take Certificate.before through
100,000. Add 1 to reach 100,001. Reuse 100,000 to make 200,000,
400,000 and 800,000 by doubling. Add 200,000 to that last value,
then add 1. The sorted circuit contains all four weights. The
arithmetic lemma uses entry counts including the initial unit, so
the last lower bound there is 27 entries.

Together with Spectrum.simultaneous and Realize.simultaneous,
this means a single 26-row graph supports all four typed queries.
The four queries may have different starting registers. This
does not assert four different costs for one fixed name.
The shared-chain theorem and the two transfer theorems are
checked separately. Their combination here uses the positive
costs in the table above.

## Experiments and scope

Run `node indexed/count/evaluate.mjs` from the lean4lean directory.
The independent model enumerates chronological binary bodies,
assumptions and outside rows through n=5. At five rows it tests
46,575 tables and finds 170 distinct weight sets, exactly the sets
obtained by a separate increasing-chain generator. Singleton
expansion counts at that size are 0 through 11, then 13, 14, 15,
16, 17, 19, 23 and 31. For weight 1,000,001 at depth 23, the
doubling-only search visited 599,407,907 states and the sharper
search visited 28,306,935. The same script constructs the shared
26-row graph and checks the four exact costs by direct expansion.
These are JavaScript observations.
The Rocq proofs do not depend on the JavaScript implementation
or on its reported state counts.

[Replay instructions](../REPLAY.md) keep the typed, arithmetic and
historical records separate. Neither completion flag is raised.
