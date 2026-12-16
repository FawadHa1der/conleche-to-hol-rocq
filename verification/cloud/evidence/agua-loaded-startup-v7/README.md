# Seventh startup selection

The [plan](delta.json) uses the [request plan](../agua-elf-request-rows-v1/plan.json)
as a delta base. Its 3,826 modules and 46,832 imports match the
[sixth selection](../agua-loaded-startup-v6/README.md). PinRows
specifies the persistent and scratch tiers before reflexivity.
SliceRows reduces the boolean control and exposes the same read in
both arguments before comparing words.

The [driver](../../rocq_incremental.py) can now finish independent work
after a verified single-process compiler timeout in compile-only mode
with `--keep-going`. It still records a failed build, withholds the
object and blocks dependents. The [timeout check](../../rocq_timeout.py)
compares the request, limit, admission, sample history, process identity,
signals and memory counters. It rejects incomplete stops. The driver
rechecks evidence before final accounting. The [archive reader](../../rocq_diagnostic_archive.py)
supports both legacy terminal stops and continued diagnostics. The
recursive checker and the time and memory budgets are unchanged.
The incremental, forecast, archive, terminal, delta and Linux job
test suites passed 106 tests before this build.

The [result](check.log) and [archive](verify.json) confirm 3,762
reuses, 31 new compiles, 8 source errors, 1 timeout and 24 blocked
modules. Fourteen successful compiles followed the timeout.
The [origin check](check-origins.log) covered 47,180 files. The
forwarding proof now takes 3.061 seconds after a 300-second timeout
and PinRows takes 2.492 seconds. Both grouped assumptions queries
reported closure under the global context. One includes
`AguaLPendingGraphConflict.closed_history_impossible`, which rules
out the old worker-entry state on a live visit. No kernel acceptance
or worker execution is inferred.
