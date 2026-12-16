# Repair worker proof steps

The [worker run](../agua-worker-core-local-v2/README.md) left six
errors. [This retry](delta.json) changes only those proof bodies.
It specializes the scratch entry to its actual local variables,
handles the empty persistent level list before using a successful
read, preserves the start state during the pin scan and supplies
explicit slot and range bounds for the memo operations. The 3,528
modules and 41,411 imports are unchanged. The [base](../agua-elf-request-rows-v1/plan.json)
is unchanged. `full_port_complete=false`.

## Diagnostic result

[The diagnostic](verify.json) reused
3,486 modules and compiled 34, including memo rehash and transfer,
worker order, the actual visit simulation conditional on call
correspondence, the machine increment, zero level and quotient width.
[Compiler review](check-origins.log) verified 42,313 files for 3,520
successes. The exact queue equality, basis pin search and axiom
record application failed. Five dependent modules were blocked.
No kernel ran. `full_port_complete=false`.
