# Track live memo payloads across puts, clears and rehashes

Start with the original memo table, then recover Low directly from
the checked guard on a put. Transport this invariant to each lookup
in the worker. The [constructor proof](../agua-worker-copy-loop-v3/README.md)
retained a matching-slot premise at lp_go. The new target attempts
to derive this for both roots. List and substitution read
requirements and the original starting-state premises remain.

The [plan](retry-plan.json) rehashes all 3,857 sources and reparses
4 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler result

The [driver](verify-driver.log) exited successfully. The [origin
review](check-origins.log) verified all 3,857 compiler results across
49,062 files. There were 3,853 matching reuses and 4 new
compiles. No modules failed or were blocked. The [archive](verify.json)
matched all 7,787 files. The new objects are [saved separately](new-compiler-outputs.tar.gz.sha256).

AguaLPendingTempMemoOrdered.both transports the live memo table
through puts, clears and rehashes. The previous matching-slot
hypothesis is discharged on both infer and whnf paths. The initial
store, table and row invariants, substitution and lookup reads
are still explicit.
These additions await recursive kernel checking. `full_port_complete=false`.
