# Check the worker handoff and its two parameter extensions together

[Compare](compare.py) replaces just the three uncompiled query roots from
[worker lists](../agua-worker-list-audit-v1/README.md), [parameter start](../agua-worker-param-start-v1/README.md)
and [parameter names](../agua-worker-param-names-v1/README.md). The full and
targeted plans match with 6,329 sources, 86,373 imports and 23 targets.
All 6,064 rows of the previous compiler selection remain unchanged.

The [independent comparison](check_merge.py) reconstructs the [expected
selection](static-review.json) from the pinned earlier plans, query lists
and extra dependencies. All 529 names from 161 modules occur in the same
order. The new command imports the exact union of the three dependency
closures. Their individual sizes were 6,211, 6,221 and 6,327. Combined,
there are 6,328 distinct dependencies. This reduces repeated loading.
Actual elapsed time depends on the compiler.

From the repository root run `python3 -B verification/cloud/evidence/agua-worker-name-audit-v1/compare.py`,
then `check_merge.py --family worker` and `test_merge.py` in the same way.
The [mutation tests](independent-tests.log) cover edits to query names,
order, source bytes, the dependency expansion, targets and simulated
timing logs. The static review provides no compiler or kernel credit.

`proof_acceptance=false` and `full_port_complete=false`.
