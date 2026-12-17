# Presizing and the production of nonempty rule tables

The [original selection](../agua-worker-presize-build-v1/README.md)
timed out while closing go. The [diagnostic](../agua-worker-sum-focus-v2/README.md)
split the proof into interpreter steps. The [comparison](compare.py)
checks the saved original against its pin and holds all statements,
imports and report queries fixed. The targeted replan took 0.8385
seconds. An independent 9.022-second traversal reproduced the same
6,703 source hashes, 95,880 imports and 65 targets.

The [monitored build](driver-exit.json) compiled AguaLPendingRuleSum
in 17.479 seconds and AguaLPendingRuleStored in 14.919 seconds.
Closing go took 0.778 seconds. The [origin check](check-origins.log)
verified these two new compiles and all 6,701 prior successes.
The [archive](verify.json) compared against the working tree. The
[new object archive](new-compiler-outputs.tar.gz) contains both
new successful outputs.

[Coverage](coverage.json) spans 1,715 names in 338 files. All 20
commands closed, including the 15 prior commands with matching
provenance. The totals are 932 x64 and 783 worker names. Run the
pinned Python with `-B` on [compare.py](compare.py), then on
[presize_reports.py](../agua-worker-presize-build-v1/presize_reports.py)
with `--finish agua-worker-presize-build-v2`.

The numeric path retains the original stream and earlier-target case.
On a pin match it reaches the first rom_names_to in 375,428–375,524
steps. The worker proof derives the sources needed by reached successful
cons_block_recs_push calls. Live and Published across other updates,
the rest of the ROM traversal and the complete correspondence remain
open. See the [recursive request](../agua-worker-presize-audit-v2/README.md).
Compilation alone gives no recursive result. `full_port_complete=false`.
