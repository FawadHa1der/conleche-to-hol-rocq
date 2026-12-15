# Recursive audit of the pending verdict and x64 guard

This [launch](launch-tool-return.json) reuses the [completed compilation](../agua-pending-verdict-v9/README.md)
with the same [plan](plan.json) and [source pins](pins.json). The
agua-verdict profile includes the interrupted ELF driver's 1,333
modules with unchanged source hashes. The expanded plan contains 2,013
modules, 24,187 direct project imports and seven roots.

The recursive coqchk -o command records its progress in the runtime
command log. Limits are 14,400 seconds, 10 GiB resident memory and
7 GiB required headroom. The launch alone gives no audit credit.
The terminal receipt, full log and context summary remain pending.
`full_port_complete=false`.
