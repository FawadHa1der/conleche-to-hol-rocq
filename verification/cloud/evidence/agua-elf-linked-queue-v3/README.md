# Reduce the frontend heap projection before rewriting the marker

[The previous diagnostic](../agua-elf-linked-queue-v2/README.md)
stopped the dependency chain at AguaLPendingFrontend. The revised
proof reduces the heap projection on the record with restored caller
locals. The theorem, dependency list and other 5,510 input sources
are unchanged. [Plan](delta.json) uses the
[request base](../agua-elf-request-rows-v1/plan.json).
[Receipt selection](forecast.json) found 5,508 eligible compiles and
three missing ones. Compilation and recursive checking remain open.
`full_port_complete=false`.

## Successful diagnostic

All 39 targets and 5,511 modules compiled with 70,202 direct imports.
The [driver](driver.log) reused 5,508 successful objects and compiled
AguaLPendingFrontend, AguaLELFLinkedQueue and AguaLELFQueuedRows.
The [review](diagnostics.json) found no failed or blocked modules.
The [restore](restore.json) compared 11,086 retained files and the
[origin recheck](check-origins.log) validated 65,578 files across
the full set of successful compiler inputs.

The frontend derives OrderedChecks from the successful handoff and
input bound. The [queue theorem](../../../../rocq/AguaLELFLinkedQueue.v)
relates the recorded phase B calls to the unique typed queue.
[Sequential rows](../../../../rocq/AguaLELFQueuedRows.v) connects the
prepared entry with fewer than two jobs to the print entry, with the
queue and physical memory witness attached to the accepting arguments.
It still needs the prepared state. It does not execute real libc or
establish all semantic subcall simulations. Recursive checking remains
pending. `full_port_complete=false`.
