# Bound packed child handles and isolate unrelated arena writes

Retry the [previous compiler selection](../agua-worker-copy-prep-v2/README.md).
Use standalone half-word bounds, expose the keyed probe once and
rewrite away the other arrays before reducing the cursor read.

The [plan](retry-plan.json) rehashes all 3,994 sources and reparses
the changes against the fixed dependency graph. The driver checks both
dependency reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 3,970 verified reuses, 16 new successes,
1 direct failures and 7 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 8,157 files and the [origin check](check-origins.log) verified
3,986 successful compiles across 51,674 files.

The worker target, AguaLPendingTempReadSites.both, compiled. The
compiler reports a closed global context. The key, slice, and state
premises remain part of its type. An incomplete module path for the
unrelated-write lemma in X64RomArenaSource blocked the reader.
No new kernel credit is claimed. `full_port_complete=false`.
