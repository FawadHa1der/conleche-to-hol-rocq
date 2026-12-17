# Use qualified references in the worker integration

The [first integration](../agua-worker-copy-loop-v6/README.md)
reached Qed and then exceeded the RSS limit. Remove the five
module aliases to avoid serializing large nested modules. Keep
the theorem statement, proof, Print Assumptions and resource
policy intact.

The [plan](retry-plan.json) rehashes all 3,859 sources and reparses
1 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 3,859 compiler results across
49,186 files. There were 3,858 matching reuses and 1 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 7,767 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

The [measurement](measurement.json) binds the two final receipts.
Expanding all five earlier aliases gave exactly the new source text.
Peak sampled memory fell from 4,317,106,176 to 3,537,518,592 bytes.
The earlier run stopped at 37.826 seconds. The new compile took
22.869 seconds under the same policy and produced an 8,425-byte
object. The query on both reported closure under the global context.

AguaLPendingTempSliceOrdered.both now uses input conditions at
sl_memo, sls_memo and rec_fire_levels for both worker roots.
Initial invariants, replacement vectors, list widths and the
environment conditions remain explicit.
These additions await recursive kernel checking. `full_port_complete=false`.
