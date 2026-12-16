# Separate register preservation from the concrete push state

Prove the two register reads over arbitrary flags and values.
Specialize them to the actual masked result and spill. The projection
tactic now binds fresh names for the input-index and guard proofs.
The preceding diagnostic supplies 3,916 checked compiler receipts.
No import changes.

The [fixed-graph retry](retry-plan.json) checks every current source digest
and reparses the changed imports. Expand the [delta](delta.json) as in the
[first diagnostic](../agua-ordered-effects-v1/README.md).

`full_port_complete=false`.

The driver exited 1 after 3,916 reuses and five new compiles.
`X64NanonPushHead` now passes within the original bound, as do
`X64NanonPushRun` and `AguaLPendingMissRoutes`. No timeout remained.
Three source errors blocked three dependents. The 7,951-file
archive compared exactly. The origin checker verified 3,921 successes.
The return proof still requires imports for its assumption reports.
No kernel credit.
