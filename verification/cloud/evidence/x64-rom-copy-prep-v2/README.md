# Evaluate local writes with the continuation abstract

Retain the [focused closure](../x64-rom-copy-prep-v1/README.md).
Prove the local assignments for any remaining statement and any
state with a zero cursor. Only then instantiate the statement with
the actual arena bounds checks. The reader proposition is unchanged.

The [plan](retry-plan.json) rehashes all 1,559 sources and reparses
the changes against the fixed dependency graph. The driver checks both
dependency reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,551 verified reuses, 5 new successes,
1 direct failures and 2 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,204 files and the [origin check](check-origins.log) verified
1,556 successful compiles across 20,046 files.

X64RomArenaSource and its four blocked successors through the
source copy compiled. The remaining failure in X64RomCopyPrepRun
uses the local hypothesis RDX where a register is expected.
No new kernel credit is claimed. `full_port_complete=false`.
