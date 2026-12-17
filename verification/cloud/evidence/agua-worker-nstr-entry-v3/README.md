# Group assumption queries and use distinct step hypotheses

All ten sources here were blocked or stopped in the [previous
diagnostic](../agua-worker-nstr-entry-v2/README.md). Preserve the
exact ordered theorem names and query them together per file.
In the producer witnesses, distinguish each step from the global
byte constructor B. Use the unchanged standard compiler policy now
that a single assumption traversal alone took 39.27 seconds.

The [plan](retry-plan.json) rehashes all 4,065 sources and reparses
10 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

The [grouping check](review-groups.sh) compared each file to the
previous staged sources. It matched all [25 ordered names](groups.log)
and every byte before the assumption queries in the nine x64 files.
It also checked that the worker change consists solely of the local
step names. Compiler and kernel review are pending.

## Compiler diagnostic

The driver exited 1 with 4,051 verified reuses, 5 new successes,
3 direct failures and 6 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 8,224 files and the [origin check](check-origins.log) verified
4,056 successful compiles across 53,648 files.

The five new compiles include the first block in the interner, its
hash and guard, and the driver through the first frame reservation.
The grouped assumption checks finished within the standard limit.
The result is conditional on the existing premises including the
choice stream. Exhaustion remains possible.

The next failures concern the comparison in X64NstrFind, the count
store in X64NstrPush and the guard in AguaLPendingTempListProducers.
All three [diagnostics](driver.log) are retained.
No new kernel credit is claimed. `full_port_complete=false`.
