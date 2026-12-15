# Direct application of the acceptance theorem

The [previous build](../agua-loaded-elf-driver-v4/README.md) reached
1,323 of 1,333 modules. The new [plan](plan.json) preserves all 18,311
project imports and changes just [AguaLDriverObservation](../../../../rocq/AguaLDriverObservation.v).
The statement of `driver_verdict`, the type and body of the driver
result, and every other module remain unchanged. The proof uses the
forward implication of `source_acceptance_result input pins` on the
acceptance witness. This avoids asking the tactic to infer the direction
and arguments while matching the staged computation.

Use the same integrated profile, source roots and compiler limits as
before. Reuse requires rechecking each selected object against the
previous compiler receipt. Compilation and the recursive kernel audit
remain pending. `full_port_complete=false`.
