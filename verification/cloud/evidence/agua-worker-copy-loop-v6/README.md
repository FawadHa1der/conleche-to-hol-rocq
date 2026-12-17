# Use the actual caller state for the level slice read

Instantiate the [ls_node argument](../agua-worker-copy-loop-v5/README.md)
at the state after the three local writes. The same list invariant
still applies to its heap.

The [plan](retry-plan.json) rehashes all 3,859 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Resource stop

The [driver](verify-driver.log) exited 1. The [verified archive](verify.json)
covers all 7,774 files. The [origin review](check-origins.log) matched
3,858 compiler results including AguaLPendingTempSliceCalls. The
worker theorem reached Qed but the process exceeded the 4 GiB limit
at 4,317,106,176 sampled bytes. The result has a resource stop and
no marker for AguaLPendingTempSliceOrdered. No credit is given for
that module. `full_port_complete=false`.
