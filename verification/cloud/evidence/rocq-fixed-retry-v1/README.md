# Fixed dependency retries

When a diagnostic fails in a proof script, repeating provisional dependency
parsing for the entire graph is unnecessary if the dependency graph stays
fixed. The [retry planner](../../rocq_fixed_retry.py) requires an independently
pinned prior plan, recreates the source index and hashes every selected
file. It checks the exact set of intended edits. Only those edits go
through the provisional import parser. The original target order, paths
and imports must still match. An unexpected edit, conflicting duplicate,
or changed import stops this route. Run the full planner for changed graphs.

The driver must still run the two coqdep commands, verify every compiler
origin and input, and check the entire selected graph recursively before
kernel credit. The planner neither reads proof objects nor reuses receipts.
The [31 tests](tests.log) include both planner paths, digest and flags,
duplicate and missing files, changed imports, edits during parsing and
overwrite refusal. `full_port_complete=false`.

The [benchmark](benchmark.py) compares the historical change from
the [fourth](../agua-live-rows-v4/README.md) to the [fifth](../agua-live-rows-v5/README.md)
diagnostic. It requires the original fifth source revision and generated
files. Both planners must reproduce the reference plan, pins and delta
byte for byte. Timings include delta generation. They exclude compilation
and kernel checking.

## Recorded run

The [measurement](benchmark.json) on 6,841 sources took 0.622 and
0.497 seconds with the fixed graph and 7.996 seconds with the full
planner. This is a 12.8–16.1× speedup for this planning step. Both
outputs matched all three reference files. Timings vary with cache
state, machine load and source size.
