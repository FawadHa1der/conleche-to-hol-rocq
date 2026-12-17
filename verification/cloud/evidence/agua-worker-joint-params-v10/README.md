# Reader tag and scan branches

Keep the continuation and memory store opaque to tactic reduction.
Prove the carry comparison and off-stack chain before instantiating
the concrete machine states. Preserve all step and run statements.

The [fixed-graph retry](retry-plan.json) checks every current source digest
and reparses the changed imports. Expand the [delta](delta.json) as in the
[first diagnostic](../agua-ordered-effects-v1/README.md).

`full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 4,004 verified reuses, 0 new successes,
2 direct failures and 6 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 8,071 files and the [origin check](check-origins.log) verified
4,004 successful compiles across 51,752 files.

The abstract carry proof passed. The two command traces now stop
at the tag conditional jump in spill_steps and just before closing
one_char. Both are timeouts. Neither blocked run was executed.
No new kernel credit is claimed. `full_port_complete=false`.
