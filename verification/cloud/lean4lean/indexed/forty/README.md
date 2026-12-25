# Four targets for forty calls

[JointPrice.exact](JointPrice.v) proves that one publicly admitted
table can realize the four singleton expansion counts **99,999,
100,000, 999,999 and 1,000,000** within a body-reference budget c
exactly when c ≥ 40. Count each written forwarding reference after
[peeling metadata](../peel/README.md) once. The table is shared.
There is no limit on rows or arity in this lower bound. The four
external queries are separate and free. Stopping with a nonempty
residual is allowed.

[JointPrice.typed](JointPrice.v) proves the same minimum with 19
rows, typed identity probes and uniform arrow-tree annotations. The
witness uses width at most five. We have not minimized row count
or width conditional on spending exactly 40. These are expansion
counts, including counts where the evaluator runs out of rounds.

## Why all forty are necessary

[Compile.compile](../slots/Compile.v) assigns a single valid graph
to the entire stripped table. All positive singleton prices must
occur in its score list. [Slice](Slice.v) partitions the expense by
the price each declaration produces. Replacing rows above a cutoff
by empty words retains every price at or below it because each
nonempty gate costs strictly more than each input. No assumption on
the order of independent declarations is needed.

| Prices of charged rows | Required references | Reason |
|---|---:|---|
| Up to 99,999 | 31 | Exact price obstruction at 30 |
| 100,000 | 1 | Positive input needed |
| 100,001 through 999,999 | 7 | Six calls grow too slowly |
| 1,000,000 | 1 | Positive input needed |

1. The [peak](../slots/Peak.v) at 30 is 108,256. That upper bound
   leaves 99,999 unresolved. [Distinct](Distinct.v) shows that,
   with i calls already spent, at most one distinct price can exceed
   M(i−1), using saturated subtraction. A gate with k inputs at total
   cost c therefore either repeats one price or produces at most
   1 + (k−1) M(c−k) + M(c−k−1).
2. [Hole](Hole.v) turns this into a necessary test. Above the mixed
   bound, k must divide d−1 and the quotient must pass the test at
   budget c−k. Exhausting the test depth defaults to the peak bound.
   Thus a negative result is conclusive. At depth seven the test
   rejects 99,999 at 30. The only surviving first step would require
   49,999 at 28. The next candidates are 24,999 at 26 and 16,666 at
   25. Both fail. Acceptance by this test alone proves no existence.
3. [Gap](Gap.v) bounds the increase from a price ceiling a ≥ 10
   through six more calls by 9a+4. Starting at 100,000, this is
   900,004, short of 999,999. Each immediate successor also needs
   at least one reference in its own price band.

The [witness](Witness.v) first makes 99,999 with 31 references.
One more gives 100,000. Three copies of 100,000 and two copies of
99,999 plus the gate increment give 499,999. Doubling and adding
one gives 999,999. One last reference gives 1,000,000. The four
registers in ascending target order are 14, 15, 17 and 18, counting
from zero. The proof verifies binary score computation against the
natural-number semantics before transporting it to the original
LeanPort evaluator and the translated semantic reader.

The [JavaScript search](../slots/experiments.mjs) is independent
experimental evidence. For kernel logs see [REPLAY](../REPLAY.md).
