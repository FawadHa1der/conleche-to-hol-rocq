(** Pool entry, preservation and the two live scratch slices. *)
From ConLeche Require Import
  AguaLPendingWorkerPoolRows
  AguaLPendingWorkerPoolSlices
  AguaLPendingWorkerPoolEntry
  AguaLPendingWorkerPoolCursor
  AguaLPendingWorkerPoolAccess
  AguaLPendingWorkerPoolVisit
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
  AguaLPendingLocalCalls.effects.
