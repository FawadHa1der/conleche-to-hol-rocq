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

## Compiler diagnostic

The driver exited 1 with 6,098 verified reuses, 157 new successes,
13 direct failures and 77 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 13,989 files and the [origin check](check-origins.log) verified
6,255 successful compiles across 76,867 files.

Twelve proof errors and the 45 s PiCode timeout left the combined
report blocked. The [full build archive](verify.json) preserves the
diagnostics. The [new objects](new-compiler-outputs.tar.gz.sha256)
match the compiled outputs. Reuse only verified successes and keep
all 618 names for the next attempt. The [cost comparison](../agua-worker-import-cost-v1/README.md)
covers three files that were still blocked in this run.

No new kernel credit is claimed. `full_port_complete=false`.
