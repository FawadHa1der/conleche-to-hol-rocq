(** Verify both tiers and their use at reached interner calls. *)
From ConLeche Require Import
  AguaLPendingWorkerScratchRecord
  AguaLPendingWorkerScratchWrites
  AguaLPendingWorkerPushRows
  AguaLPendingWorkerPushViews
  AguaLPendingWorkerInternerViews
  AguaLPendingWorkerInterns.

Print Assumptions
  AguaLPendingWorkerScratchRecord.append
  AguaLPendingWorkerScratchWrites.writes
  AguaLPendingWorkerPushRows.all_rows
  AguaLPendingWorkerPushRows.tags
  AguaLPendingWorkerPushViews.push_views
  AguaLPendingWorkerInternerViews.stable
  AguaLPendingWorkerInterns.interns
  AguaLPendingWorkerInterns.required.
