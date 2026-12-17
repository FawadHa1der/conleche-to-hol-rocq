# Check the worker and rule queries together

[Compare the plans](comparison.json) and [reconstruct the query sequence](static-review.json).
Replace the two draft report roots by one preserving all 529 worker
and 89 rule queries in order. Keep the proof modules, imports and other
targets. This gives 6,345 modules, 86,788 imports and 24 targets.
The two candidate reuse origins are agua-worker-list-stores-v2 and
agua-worker-call-audit-v1. Only checked successful compiles may be reused.

The [tests](tests.log) use source mutations and synthetic compiler logs.
The expansion fixture reads the pinned dependency rows from the earlier
parameter names extension. The first test invocation looked in the rule
directory for those rows and was corrected before recording the test result.
The [reconstruction](check_merge.py) must also check the real report log
after compilation. Source checks give no proof credit. `full_port_complete=false`.
