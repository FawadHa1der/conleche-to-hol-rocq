# From the checker result to the harness status

This [plan](plan.json) adds two proof drafts to the [seven targets](../agua-pending-verdict-v3/README.md).
It covers 2,001 modules and 23,978 imports. The integrated profile
accepted the source graph, including the unchanged 1,333-module ELF
closure and all 1,040 modules in the [source plan](../agua-source-pending-v2/README.md).
This is a dependency check only.

[AguaLProcessStatus](../../../../rocq/AguaLProcessStatus.v) models the
exit value of `print_verdict` in ConAgua `main.c`, lines 79–95, SHA-256
`5a2cf3d88c14d7f1e3053eb2b81263b41495c901b762564af752d1e083bddbbf`.
It uses RDX and RAX from the checker return. The proposed equivalences
distinguish acceptance, rejection, decline and the three sources of
status 3. They preserve the resource condition on the reverse direction.

[AguaLPendingFailedReads](../../../../rocq/AguaLPendingFailedReads.v)
relates the first failing group call and earlier successful calls to the
pending array in the heap passed from phase A. The stronger statement
about decoded groups needs the queue relation on that heap. The new
[bytes_status](../../../../rocq/AguaLELFVerdict.v) keeps the execution
witness shared across the register, heap and status observations.

The C code, printing and process exit instructions are outside this
model. The byte theorem still uses the prepared checker call with
separate buffers. There is no claim here that the harness constructs
that call or that the returned verdict agrees with ConRon. Compilation
and recursive checking are pending. `full_port_complete=false`.
