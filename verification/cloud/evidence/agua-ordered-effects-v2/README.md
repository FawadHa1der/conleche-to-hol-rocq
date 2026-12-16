# Repair five ordered worker and native proofs

Fix only the five direct failures. The 3,799 earlier successes remain
eligible for validated reuse. No statement or import changes.

The [fixed-graph retry](retry-plan.json) checks every current source digest
and reparses the changed imports. Expand the [delta](delta.json) as in the
[first diagnostic](../agua-ordered-effects-v1/README.md).

`full_port_complete=false`.

The driver exited 1 after two verified compiler timeouts, two source
errors and 19 blocked modules. All 3,799 eligible successes were reused
and 14 more compiled. The 7,831-file archive compared exactly, and the
origin checker verified 3,813 successful compiler results.

The timeouts occurred during the one-word pool proof after its final
arithmetic tactic and during conversion of the probe cells after recording
a name. The GCD proof failed to expose the call, and the final installation
report lacked direct imports for earlier theorems. No kernel credit.
