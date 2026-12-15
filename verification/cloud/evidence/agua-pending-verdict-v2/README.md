# Join the source-level error checks with the ELF driver

The [plan](plan.json) retains the seven targets in the [previous
selection](../agua-pending-verdict-v1/README.md) and adds one module.
There are 1,999 modules and 23,943 imports. The [source calculation](../../../../rocq/AguaLAbortClass.v)
of a class uses the same `evalBin BAnd code (W 3)` expression as
[the register observation](../../../../rocq/AguaLDriverErrorObservation.v).
[AguaLDriverAbortClass.same_class](../../../../rocq/AguaLDriverAbortClass.v)
connects them by definitional equality.

Separating that expression lets the [source error check](../agua-source-aborts-v1/README.md)
and [pending record check](../agua-source-pending-v1/README.md)
run without the 46 decoder groups or the 57 inlining batches.
AguaLNoVerdict now depends on 395 modules including itself, down from
1,323. AguaLPendingAbortItem goes from 1,544 to 620. The integrated
run keeps the complete x64 dependencies and the same byte-execution
witness. The original ELF checker and all 1,333 of its module hashes
are unchanged.

Use these three plans in order. Compilation and kernel checking of the
extensions are pending. The new statements do not supply the upstream
checker error, the installation invariant or the general fuel bound.
`full_port_complete=false`.
