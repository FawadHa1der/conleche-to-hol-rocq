# Pass the actual saved sibling handles to the continuation

Both return traces pass the entry RAX to the next sibling trace.
The list value is saved at the zero call and the zero value at the
successor call. Each handle still comes from the same numeric run.
Compile the [focused memory equality](../x64-rom-check-vector-focus-v1/README.md) in
both vector proofs and keep both assumption reports in the selection.

The [plan](retry-plan.json) rehashes all 1,787 sources and reparses
4 new or changed modules. The driver checks both dependency
reports, pins and matching compiler origins again.

`proof_acceptance=false`, `full_port_complete=false`.

## Compiler diagnostic

The driver exited 1 with 1,768 verified reuses, 11 new successes,
1 direct failures and 7 blocked modules. The [driver check](verify-driver.log)
matched the terminal tool return. The [archive](verify.json) matched
all 3,703 files and the [origin check](check-origins.log) verified
1,779 successful compiles across 24,197 files.

Both handle continuations and both vector proofs compiled. The
conversion of five writes in the all-pins caller reached the 300-second
limit. The [focused update](../x64-rom-check-outer-argument-focus-v1/README.md) compiled in
3.35 seconds. The seven blocked modules include the two reports.

No new kernel credit is claimed. `full_port_complete=false`.
