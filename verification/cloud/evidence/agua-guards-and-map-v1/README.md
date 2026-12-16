# Single diagnostic for the remaining guard and mapping targets

Run [this plan](delta.json) after the [linked build](../agua-elf-linked-queue-v2/README.md).
It uses the [print request base](../agua-elf-print-request-v1/plan.json).
The [guard selection](../agua-pending-guard-integration-v1/README.md)
and [mapping selection](../x64-main-map-return-v1/README.md) agree
on all 458 shared prerequisites. The 46 roots in this plan require
3,200 modules and 37,761 direct imports.

The [source comparison](selection.json) found 3,176 entries identical
to the linked plan. It lists the 24 additions. That comparison does
not establish that those 3,176 compiler receipts and every required
object are available. Authenticate them before reuse. The combined
source digest covers all 5,535 modules and 70,743 direct imports.
Regenerate it after any repairs.

The guards still require cache and semantic simulations. The foreign
service frames remain assumptions. No compiler or kernel result is
claimed for this selection. `full_port_complete=false`.

[This launch](launch-tool-return.json) uses an [exit wait](after-linked.py)
on the original driver process. It checks the identity and start time,
waits for exit and requires a complete successful diagnostic result
before launching the next compiler. Its process ID is specific to
this attempt. On another machine use the incremental driver directly
with restored origins and fresh output paths.

The [wait](wait-linked.log) exited after the linked build reported
one error. [The terminal result](terminal-tool-return.json) records
the refusal. No compiler ran from this launcher. None of the three
missing markers is in this selection. A [separate diagnostic](../agua-guards-and-map-v2/README.md)
uses the same plan with the original successful compiles.
