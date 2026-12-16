# Recursive audit of the prepared sequential return

This run follows the [2,062 Linux compiles](../agua-elf-return-trace-v1/README.md)
with the same source and object hashes. Use the same plan delta and
the same base as the compiler run. One `coqchk -o` command covers all
ten roots. The earlier seven-target verdict check remains the last
completed audit for this chain until this run passes review.

[The launcher](after-worker.py) waits for the identified worker
compilation to exit before it checks the separate return selection.
It binds the original worker and compiler identities and the full
source graph. A compile failure in the independent worker selection
does not invalidate the 2,062 return compiles. The ordinary Linux
runner still checks every admission and controls execution under
the shared lock. The launch record is specific to this instance.

Use [inspect-start.py](inspect-start.py) when the kernel request
exists and [inspect-finish.py](inspect-finish.py) after exit.
The checks cover the compiler origin, original plan and inputs,
kernel command and policy, trace completeness and final context.

Pending review. `full_port_complete=false`.
