# The phase-A list boundary and the first x64 interner frame

The [full source selection](initial.json) has 6,233 modules and
84,294 imports. It retains all 4,048 entries from the [first
result selection](../agua-worker-nstr-return-v1/README.md), adds
19 drafts and pulls in 2,166 other modules from the [112-target
request](../agua-worker-call-audit-v1/README.md). Both [planners](compare.py)
matched on the full plan and pins. No proof launch used this selection.

The [handoff draft](../../../../rocq/AguaLPendingTempListHandoff.v)
carries persistent list widths through the preceding worker visits
and scratch resets. Pin 53 uses the physical zero result. The [typed
table bridge](../../../../rocq/AguaLPendingTempListTyped.v) still needs
a typed persistent observation of the installed data, or a separate
direct proof of the physical widths. Worker entry, visit order, tables
and graph conditions remain explicit.

Start with the [smaller compiler diagnostic](../agua-worker-nstr-entry-v1/README.md)
to test the other 40 sources first. Check the exact plan again after
any repairs. Both roots in the smaller request and all three roots
here still require coqdep, compiler and kernel checks.

`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
