# All five independent output targets compiled

[All 461 modules](diagnostics.json) compiled under Linux. The
[origin review](check-origins.log) verified 5,931 files and the
original compiler receipts, including all 454 reused objects.
The last seven cover the ELF relocation bytes and PLT instruction,
dispatch and symbols, output service and its mathematical model,
and request image pieces. The service definition has no assumptions
query. The six queries in these new compiles each report closure
under the global context.

| Run | New | Reused | Blocked | Follow-up |
| --- | ---: | ---: | ---: | --- |
| [1](../agua-elf-output-local-v1/diagnostics.json) | 2 | 444 | 14 | Bound the right shift with division lemmas |
| [2](../agua-elf-output-local-v2/diagnostics.json) | 1 | 446 | 13 | Qualify X64OutputSteps.relocate |
| [3](../agua-elf-output-local-v3/diagnostics.json) | 0 | 447 | 13 | Bound the table index by 159 |
| [4](../agua-elf-output-local-v4/diagnostics.json) | 7 | 447 | 6 | Qualify X64ELFMapping.relocate |
| [5](diagnostics.json) | 7 | 454 | 0 | Return to the [full selection](../agua-elf-main-return-v3/delta.json) |

Each pass includes a source plan delta against the same
[base](../agua-elf-print-request-v1/plan.json), original receipts,
logs, an independent classification of failed and blocked modules,
and new objects where present. The [register result](../agua-elf-output-local-v2/driver.log)
compiled in 2.30 seconds after the previous 300-second stop.
These are compiler results. The fifteen linked extensions,
recursive kernel checking, external runtime and whole-program
correspondence remain open.

`full_port_complete=false`.
