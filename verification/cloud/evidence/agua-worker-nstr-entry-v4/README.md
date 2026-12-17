# Isolate the first probe, count store and list guards

Retry the same two entry targets from the [third diagnostic](../agua-worker-nstr-entry-v3/README.md).
Keep the probe state abstract through the first load and use the last
store on the concrete syntax of the count update. In the worker, recover
the successful guard values, copy and store from the step hypotheses.
Keep all public statements and assumption checks. Use the ordinary
compiler limits with independent failures recorded.

The [plan](retry-plan.json) rehashes all 4,065 sources and reparses
3 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 4,056 verified reuses, 6 new successes,
1 direct failures and 2 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 8,224 files and the [origin check](check-origins.log) verified
4,062 successful compiles across 53,790 files.

All three repairs compiled. The six successes include the two
producer cases, a miss on the first probe, insertion and the numeric
return theorem through X64NstrGuardResult.mapped_nstr_allocation.
This is 37 of the 40 new modules in this selection. The normal
outcome requires the pushed heap, result 67108864 and caller
return address. The other permitted outcome is machine exhaustion.
The trace retains the five guard ticks in the same execution as
the original 240 ticks and the callee exit.

The single new failure is an unresolved function name in a pool
membership proof. Its two importers await the next diagnostic.
No new kernel credit is claimed. `full_port_complete=false`.
