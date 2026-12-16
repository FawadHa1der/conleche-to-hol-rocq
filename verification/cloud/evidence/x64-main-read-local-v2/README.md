# Stack writes at EOF and buffer growth

The [first run](../x64-main-read-local-v1/README.md) timed out after
the zero-length rewrite. This retry factors the close stack proof out
of the read-state calculation. The realloc call also uses the stack
address equality directly. The original declarations remain unchanged.

[The plan](delta.json) uses the [request base](../agua-elf-request-rows-v1/plan.json)
and changes only the two proof files among the same 506 modules.
Compilation and recursive checking remain open. `full_port_complete=false`.

## Retry result

[Verification](verify.json) matched 493 reuses and 11 new compiles.
The EOF proof completed in 2.108 seconds, the growth CALL in 0.889.
X64MainReadWitness failed on an arithmetic subgoal, blocking the
growth witness. [All 504 successes](check-origins.log) have exact
compiler evidence. This run grants no kernel credit.
`full_port_complete=false`.
