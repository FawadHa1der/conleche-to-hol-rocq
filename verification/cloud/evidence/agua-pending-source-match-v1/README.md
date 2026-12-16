# Prepared rows and enqueued groups on one fold

[The row proof](../../../../rocq/AguaLPendingOriginRows.v) starts
at a prepared state with zero pending count. It uses the actual residual
program to recover the count from the return marker and identify the
strictly ordered prepared declaration indices. Each item keeps its
source declaration, its decoded physical row, the original visibility
word, the promoted pointer and the occurrence of its phase B call.

[The join](../../../../rocq/AguaLPendingPrepared.v) uses the full
ordered trace returned with these reads. Starting before interning, it
threads the DECL and DLP frame through that same fold. Uniqueness of the
three words in each pending slot and the index range identify the same
position, group and visibility. This retains the successful enqueue,
its remaining suffix and the compaction call. The item decode is still
conditional on the handle and old-slot bounds described in the
[suffix proof](../agua-pending-erec-suffix-v1/README.md).

[This plan](delta.json) targets AguaLPendingPrepared alone. It needs
2,715 modules with 30,972 imports, 2,000 shared with the suffix selection.
It assumes a prepared witness and the matching handoff. The
[larger frontend selection](../agua-elf-queued-rows-v1/README.md)
addresses that premise separately. Both unpack against the
[earlier row plan](../agua-elf-request-rows-v1/plan.json).
Compilation and audit are pending. `full_port_complete=false`.
