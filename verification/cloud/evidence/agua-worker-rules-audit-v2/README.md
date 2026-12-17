# Retry the complete worker selection with smaller local imports

Use the [v1 results](../agua-worker-rules-audit-v1/README.md) as the
compiler origin. Return to the ordinary 300-second compiler budget.
The checked program computation in PiCode timed out at the shorter
trial limit and is retried unchanged.

The [comparison](comparison.json) checks all 6,345 modules, 24 targets,
86,784 imports and 618 queries against v1 and the [import cost study](../agua-worker-import-cost-v1/README.md).
The three import edits match the proposed source digests. Other changes
are inside proof bodies or fresh tactic binders. Preserve the actual
store from local 4 in intern_reserved_pins, initialize call locals
explicitly, and handle guard results before reasoning about pool capacity.
The same room argument applies at both reservation sites. The two
planners produced identical source and pin files.

The [plan](retry-plan.json) rehashes all 6,345 sources and reparses
16 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 6,255 verified reuses, 47 new successes,
5 direct failures and 38 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 13,100 files and the [origin check](check-origins.log) verified
6,302 successful compiles across 78,029 files.

All 13 diagnostic failures from v1 now compile. PiCode took
50.40 s with the identical source. Five newly reached files failed
and 38 modules remain blocked, including the combined report.

The three [measured imports](measured.log) took 1.469, 2.150 and
1.266 s. Peak compiler group RSS stayed below 1 GiB in each case.
The difference from the heavy group's median extrapolated to three
files is 44.12 s. That comparison is an estimate. The v1 build did
not reach any of those three files. The [study](../agua-worker-import-cost-v1/README.md)
and current source comparison pin each change. The first log extractor
overescaped the timing pattern. Correcting that pattern read the same
compiler logs, without rerunning any compiles.

No new kernel credit is claimed. `full_port_complete=false`.
