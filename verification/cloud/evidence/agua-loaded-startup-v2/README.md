# Buffered startup and worker proofs, second compiler attempt

The first attempt exceeded the 300-second compile limit while checking
the extension of the universe list view. The new proof introduces an
arbitrary decoded handle after the size test. This avoids reducing
finite-word division under a symbolic lookup. The statements and
definitions are unchanged. The graph syntax and lifecycle modules
compiled in 3.513 and 1.808 seconds, respectively. The same proof
pattern is used at the worker visit. The [forecast](forecast.json)
uses all 2,041 verified earlier successes when applicable. It identified
3,670 eligible compiles and 149 modules to compile across all 12 targets.

This attempt also includes the [live slice caller reduction](../../../../rocq/AguaLPendingSliceOwners.v)
and two expression push proof corrections. The [delta](delta.json) uses
the [request plan](../agua-elf-request-rows-v1/plan.json). This is a
diagnostic only. `full_port_complete=false`.

The [verified archive](verify.json) preserves 3,170 reuse markers and
five new successes. GraphState failed on the reflexive extension
tactic. PersistentLevel compiled in 196.844 seconds, of which two
proof closures took 98.421 and 97.017 seconds. PersistentSyntax then
stopped at the wall limit. The [next run](../agua-loaded-startup-v3/README.md)
preserves the bounds and original statements.
