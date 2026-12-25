# How far can a call budget reach?

A declaration may forward its argument through a word of earlier
names. Count each occurrence in the word once, including repetitions.
Look through metadata with [Strip](../peel/Strip.v) first. Charge zero
for unrecognized rows. This metric bounds the recognized forwarding
prefix. It ignores nonforwarding code, annotation size, names and
metadata depth. Query length and row count are separate parameters.

## Exact maximum

Let M(c) be the largest number of forwarding expansions from one
external name with at most c body references and unrestricted rows.
An identity costs zero references and expands once. A gate with k
operands expands once plus the sum of their costs. [Peak](Peak.v)
and [Extrema](Extrema.v) give the initial values and recurrence.

| c | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| M(c) | 1 | 2 | 3 | 5 | 7 | 11 | 16 | 23 |

For c ≥ 8, **M(c) = 1 + 3 M(c−3)**. The upper bound follows
from 1 + k M(i) ≤ M(i+k) for every k. Splitting a wide gate beats
using it whole. The witness repeats an earlier maximizing register.
[Forced.newest](Forced.v) proves that a final gate attaining the
peak with at least eight total references must use three operands,
each attaining the previous peak. Other rows can be redundant.

[Compile.project_valid](Compile.v) maps any chronological table and
query to a valid numeric graph and visible word with the same number
of expansions, equally many rows and no more body references or query
names. Each reached nonzero cost comes from an earlier register.
Calls after a blocked call are dropped. Zero costs need no operands.
This preserves counts even at stopped paths. It gives no guarantee
of preserving a residual, native event, depth bill or return value.

[Envelope](Envelope.v) applies that construction after successful
public admission from empty. For n external calls the exact maximum
is **n M(c)**. A tagged graph with a checked identity query attains
it for every arrow tree, with the translated semantic trace from
[Peel](../peel/README.md). If instead the budget includes rows,
body references and query names together, the earlier ComposeOpt
maximum for backward graphs is exact throughout this larger class.

## Sharp policy results

| Body references | Maximum for one external name |
|---|---:|
| 29 | 75,451 |
| 30 | 108,256 |
| 36 | 974,308 |
| 37 | 1,387,651 |

[Frontier.thirty](Frontier.v) makes 30 the exact minimum for a
singleton disagreement. The path must expose the argument with no
residual and the payload must be a supported local program. Normal
public WHNF then has no successful fuel while the eager method can
succeed. The existential upper witness uses a checked identity.
[Frontier.thirty_seven](Frontier.v) makes 37 the minimum to reach
the eager round count, even allowing stopped paths. Reaching this
count does not itself establish a successful eager evaluation.

[Frontier.forty](Frontier.v) and [Frontier.forty_one](Frontier.v)
recover a sharp combined threshold for variable query length. Up to
40 total units including rows and the query, both methods agree at
every fuel on exposed local programs. At 41 units a checked tagged
site witnesses a disagreement. These results do not classify the
behavior of arbitrary residual programs.

## Experiment and open question

Run `node slots/experiments.mjs` from the indexed directory. The
program enumerates 466,609 small search states up to 12 body calls
and checks their maxima against a dynamic program. It tests the
unique maximizing final arity from 8 through 120. The first observed
gap occurs at six calls, where 14 is absent and 16 is reachable.
That small gap remains experimental. A mixed-operand upper bound
alone permits 14 via operands 5, 5 and 3. Test whether 5 and 3 can
coexist with only three calls left. A useful refinement would track
which pairs of earlier prices are simultaneously available.

A separate restricted search found an exact 40-call construction
for four policy targets. The lower bound and typed witness have
separate [Rocq proofs](../forty/README.md). See [REPLAY](../REPLAY.md).
