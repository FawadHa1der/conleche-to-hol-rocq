(** Once the record positions and groups are decoded, the only remaining
    comparison for equality with the concrete installed queue is with
    the count of earlier predicted slots. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceIndex SourceRecordInstall CachedPending CachedInstallDriver
  AguaLPendingDecode AguaLPendingRichQueue AguaLPreparedSourceRows AguaLPendingSourceOrder
  AguaLPendingReady AguaLPendingChoiceSlots AguaLPendingExactQueue
  AguaLPendingSourceRank AguaLPendingSourceVisibility.
Import CachedInstallDriver AguaLPendingDecode AguaLPendingRichQueue AguaLPreparedSourceRows
  AguaLPendingSourceOrder AguaLPendingSourceRank.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingRankQueue.
Local Opaque preparedDecls SourceRecordInstall.immediate install.

Lemma at_rank mode fuel pins ds p pc :
  install (SourceRecordInstall.immediate mode fuel pins) ds initial = inr p ->
  (AguaLPendingExactQueue.ViewAt (SourceRecordInstall.immediate mode fuel pins) ds pc <->
   vis pc = rank ds (pos pc)).
Proof.
  intro Completed. split.
  - intro View.
    destruct (AguaLPendingSourceVisibility.prefix mode fuel pins ds p (pos pc) Completed)
      as (pre & Earlier & Count).
    exact (eq_trans (View pre Earlier) Count).
  - intros Same pre Earlier.
    rewrite (AguaLPendingSourceVisibility.before mode fuel pins ds (pos pc) pre Earlier).
    exact Same.
Qed.

Theorem views mode fuel pins ds p queue entries :
  install (SourceRecordInstall.immediate mode fuel pins) ds initial = inr p ->
  aligned ds queue entries -> map pos queue = indices 0 ds ->
  (entries = pendingChecks p <-> Forall (fun pc => vis pc = rank ds (pos pc)) queue).
Proof.
  intros Completed Aligned Order.
  rewrite (AguaLPendingExactQueue.views _ _ _ _ _ Completed Aligned Order).
  rewrite !Forall_forall. split; intros All pc Inside.
  - exact (proj1 (at_rank mode fuel pins ds p pc Completed) (All pc Inside)).
  - exact (proj2 (at_rank mode fuel pins ds p pc Completed) (All pc Inside)).
Qed.

Theorem installed input user levels base m count queue entries mode fuel pins p :
  AguaLPendingReady.Prepared input user levels base m count ->
  PendR m queue -> aligned (preparedDecls user) queue entries ->
  install (SourceRecordInstall.immediate mode fuel pins) (preparedDecls user) initial = inr p ->
  (entries = pendingChecks p <->
   Forall (fun pc => vis pc = rank (preparedDecls user) (pos pc)) queue).
Proof.
  intros Prepared Related Aligned Completed.
  exact (views mode fuel pins (preparedDecls user) p queue entries Completed Aligned
    (AguaLPendingChoiceSlots.decoded _ _ _ _ _ _ _ Prepared Related)).
Qed.

End AguaLPendingRankQueue.
Print Assumptions
  AguaLPendingRankQueue.at_rank
  AguaLPendingRankQueue.views
  AguaLPendingRankQueue.installed.
