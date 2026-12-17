# Span and scan slot preservation

Compose stack-slot preservation from the three concrete span writes
and the single scan write. Use local lemmas for the intervening
register-only instructions.

The [fixed-graph retry](retry-plan.json) checks every current source digest
and reparses the changed imports. Expand the [delta](delta.json) as in the
[first diagnostic](../agua-ordered-effects-v1/README.md).

`full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 761 verified reuses, 0 new successes,
1 direct failures and 3 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 1,574 files and the [origin check](check-origins.log) verified
761 successful compiles across 10,550 files.

The kept_local proof and both preliminary span stores passed. The
last command before timeout established the fit bound. The next
step constructs the live frame after checkedEnd. ScanRun is blocked.
No new kernel credit is claimed. `full_port_complete=false`.
