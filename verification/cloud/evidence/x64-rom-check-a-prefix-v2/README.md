# Keep the PUSH register update and encoded branch width

Use [v1](../x64-rom-check-a-prefix-v1/README.md) as compiler origin.
Inspect the load result before reducing the PUSH continuation that sets
RSP. Use the natural encoded width converted to Z for both branch proofs.
The [source comparison](comparison.json) verifies all declarations,
41 queries and the full plan against the incremental selection.

The [plan](retry-plan.json) rehashes all 1,822 sources and reparses
2 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.
