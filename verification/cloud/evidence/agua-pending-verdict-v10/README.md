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

The [input inspection](inspect-start.log) verified the exact 4,033
inputs to the kernel request, comparison with v9 and preservation of
all 1,333 source and direct import entries from the interrupted selection.
It also checked the executable, command and limits. From this directory
run `python3 -B inspect-start.py` with the original Linux builds and
the sources at the launch revision. This inspection excludes live output.
