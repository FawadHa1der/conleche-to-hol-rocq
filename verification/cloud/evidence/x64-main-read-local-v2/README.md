# Stack writes at EOF and buffer growth

The [first run](../x64-main-read-local-v1/README.md) timed out after
the zero-length rewrite. This retry factors the close stack proof out
of the read-state calculation. The realloc call also uses the stack
address equality directly. The original declarations remain unchanged.

[The plan](delta.json) uses the [request base](../agua-elf-request-rows-v1/plan.json)
and changes only the two proof files among the same 506 modules.
Compilation and recursive checking remain open. `full_port_complete=false`.
