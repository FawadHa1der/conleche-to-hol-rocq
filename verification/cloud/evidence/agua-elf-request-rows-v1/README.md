# From job selection to the loaded output request and declaration reads

[The combined plan](plan.json) has 5,259 modules with 66,713 imports.
It contains the entire [installed-branch plan](../agua-elf-install-branch-v1/README.md)
and [print request plan](../agua-elf-print-request-v1/README.md) with
identical source pins and dependencies. [The comparison](selection.log)
found 2,442 exact source entries with possible compiler origins in five
builds. At least 2,817 remain to be compiled across this plan. Reuse
requires full receipt and object verification. Test the smaller request
and scanner selections first to isolate errors.

[The new draft](../../../../rocq/AguaLELFOutputRows.v) attaches the
row report to the same execution through the output jump. Acceptance
requires a live checker return, prepared tag and name reads, and a
successful pending run on the installed state. Failure in phase B
also identifies prepared rows. Malformed input excludes both an
accept request and a phase B failure. Exhaustion, direct rejection
and phase A errors remain distinct.

The input, machine layout and file-slice premises of the request
still apply. Actual library operations, sufficient resources, the
semantic justification of individual decisions and final process
correspondence remain open. This is a source and planning checkpoint.
Compilation and recursive checking remain pending.
`full_port_complete=false`.
