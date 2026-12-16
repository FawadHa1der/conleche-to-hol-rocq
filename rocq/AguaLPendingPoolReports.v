(** Pool entry, preservation and the two live scratch slices. *)
From ConLeche Require Import
  AguaLPendingWorkerPoolRows
  AguaLPendingWorkerPoolSlices
  AguaLPendingWorkerPoolEntry
  AguaLPendingWorkerPoolCursor
  AguaLPendingWorkerPoolAccess
  AguaLPendingWorkerPoolVisit
  AguaLPendingWorkerPoolPrefix AguaLPendingWorkerPoolPayload
  AguaLPendingLocalCalls.

Print Assumptions
  AguaLPendingWorkerPoolRows.rows
  AguaLPendingWorkerPoolSlices.prefix
  AguaLPendingWorkerPoolSlices.preserved
  AguaLPendingWorkerPoolEntry.enter
  AguaLPendingWorkerPoolEntry.path
  AguaLPendingWorkerPoolCursor.call
  AguaLPendingWorkerPoolAccess.live
  AguaLPendingWorkerPoolAccess.required
  AguaLPendingWorkerPoolVisit.both
  AguaLPendingWorkerPoolPrefix.many_prefix
  AguaLPendingWorkerPoolPrefix.rom_prefix
  AguaLPendingWorkerPoolPrefix.str_prefix
  AguaLPendingWorkerPoolPayload.scratch
  AguaLPendingWorkerPoolPayload.required
  AguaLPendingLocalCalls.effects.
