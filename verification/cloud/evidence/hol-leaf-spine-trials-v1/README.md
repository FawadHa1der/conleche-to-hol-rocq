# Cached projection, unfold and spine trials

The [trial archive](trials.tar.gz) preserves both diagnostic sources,
each emitted ML program, receipts, logs and samples. The [review](review.json)
checks all eight receipt attachments, the successful event sequences,
and exact byte reproduction of both passing ML trials after integration.

| Case | Live time | Observation |
| --- | ---: | --- |
| Spine trace | 16.33 s | The full/IO case split and bind-run identities close the original statement |
| Leaf trial 1 | 44.65 s | Projection lookup used cn in an assumption and sn in the goal |
| Unfold | 120.05 s | Timeout during the remaining value equality after over three million search steps |
| Leaf trial 2 | 42.29 s | All 24 selected statements passed, including projection correctness and unfolding |

After substituting cn throughout the context, the projection proof
uses the original lookup. Applying the cache value theorem to the read
and local premises exposes the definition body before proof search.
The last equality search closes at two steps.

The isolated trials recheck statements and closedness with real supporting
definitions. The seven planner tests passed. The source planner verifies
the new digests and recovers the archived hashes by reversing tactic edits.
No combined replay or registration credit is taken for these tests.
