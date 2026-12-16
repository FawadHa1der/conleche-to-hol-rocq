# Preservation through reachable guard calls

The [new plan](delta.json) uses the [print request base](../agua-elf-print-request-v1/plan.json).
It retains all 3,189 [previous entries](../agua-pending-guards-v1/README.md)
and adds three drafts plus the existing AguaLWordStoreCalls module.
That module is also in the linked selection.

[Reachability](../../../../rocq/AguaLPendingGuardReachable.v) restricts the
theorem guard to the entry actually visited. [The write analysis](../../../../rocq/AguaLPendingGuardWrites.v)
bounds the writes of the four traversals and their helpers.
[The graph argument](../../../../rocq/AguaLPendingGuardGraphs.v) uses
the resulting frame to transport name, level and expression readbacks
from parameter copying to the final heap.

Remaining premises include the starting value-group decoding, extension
from the prepared heap, soundness of cached comparisons and the four
predicate results, and preservation of the cache relation. Inference,
weak head normalization and definitional equality still have separate
obligations. These drafts await compilation. `full_port_complete=false`.
