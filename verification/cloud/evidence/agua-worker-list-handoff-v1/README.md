# Persistent width across the phase A handoff

This [worker selection](comparison.json) uses the [compiled
entry](../agua-worker-nstr-entry-v5/README.md) and [prior
audit](../agua-worker-call-audit-v1/README.md). Of 6,054 modules,
3,886 match the entry selection and 2,166 additional modules match
the audit. Only the handoff and typed observation are new. Both
[planners](compare.py) reproduced the same selection and pins for
79,655 imports. The compiler still checks all source pins, coqdep
reports, reused objects and original compiler receipts.

In both files the three [assumption queries](queries.log) are
grouped into one command with the same ordered names. This avoids
multiple traversals of their shared imports. The physical proof
keeps the persistent list width as a premise. The typed bridge
requires the corresponding observation. Neither supplies a typed
persistent store from installation on its own.

`recursive_kernel_checked=false`, `proof_acceptance=false`,
`full_port_complete=false`.
