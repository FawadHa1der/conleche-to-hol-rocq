# Specialize the parent reader steps and the memo proofs

Supply the exact fuel, result, memory image and instruction at each
numeric step. Keep the recursive execution predicate opaque while
composing them. The worker proofs separate normal guards and stores,
supply concrete states for internal calls and avoid local binder
collisions. The 21 targets, import graph and statements are unchanged.
The [short trial limit](../rocq-short-trials-v1/README.md) applies.

The [fixed-graph retry](retry-plan.json) checks every current source digest
and reparses the changed imports. Expand the [delta](delta.json) as in the
[first diagnostic](../agua-ordered-effects-v1/README.md).

`full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 3,960 verified reuses, 19 new successes,
4 direct failures and 29 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 8,213 files and the [origin check](check-origins.log) verified
3,979 successful compiles across 50,993 files.

The formerly false array check now passes. The stack growth,
child path, expression routes, key inference and parameter scope
also compile. The stack restore and memo frame proofs need explicit
arguments. A key producer reuses a bound name. Explicit fuel and
predicate arguments did not prevent the x64 timeout at offset 163.
No new kernel credit is claimed. `full_port_complete=false`.
