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

## Timed result

The [build](build.tar.gz) reused all 1,323 earlier results, then
stopped on AguaLDriverObservation at 300.11 seconds. Peak sampled
group RSS was 993,660,928 bytes. The archive includes the failing
command's receipt, result, inputs other than reused objects, partial
files and samples. [Launch](launch-tool-return.json) and [driver
output](driver.log) were preserved. The outer session handle 20981
expired before collection. No terminal tool result is available.
The runner recorded a wall time stop and issued no new success marker.

The [next proof](../agua-loaded-elf-driver-v6/README.md) reasons
about an arbitrary reply before instantiating the staged result.
