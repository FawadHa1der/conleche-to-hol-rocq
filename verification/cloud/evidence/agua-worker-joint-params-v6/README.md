# Join the last six guard steps at a variable state

Apply the two proven comparisons before specializing to the concrete
stack. Allow unfolding the invocation at the worker root in the joint
path induction. The roots, imports and assumptions remain unchanged.

The [fixed-graph retry](retry-plan.json) checks every current source digest
and reparses the changed imports. Expand the [delta](delta.json) as in the
[first diagnostic](../agua-ordered-effects-v1/README.md).

`full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 3,994 verified reuses, 2 new successes,
2 direct failures and 14 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 8,079 files and the [origin check](check-origins.log) verified
3,996 successful compiles across 51,432 files.

Both joint worker modules compiled. The parameter proof needs an
explicit argument list. Rocq checked the twelve numeric steps, then
timed out at a stack-slot conversion during frame composition.
No new kernel credit is claimed. `full_port_complete=false`.
