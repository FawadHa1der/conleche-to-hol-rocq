# Repair worker proof steps

The [worker run](../agua-worker-core-local-v2/README.md) left six
errors. [This retry](delta.json) changes only those proof bodies.
It specializes the scratch entry to its actual local variables,
handles the empty persistent level list before using a successful
read, preserves the start state during the pin scan and supplies
explicit slot and range bounds for the memo operations. The 3,528
modules and 41,411 imports are unchanged. The [base](../agua-elf-request-rows-v1/plan.json)
is unchanged. `full_port_complete=false`.
