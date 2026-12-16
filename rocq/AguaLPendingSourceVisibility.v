(** The concrete cached installer sees exactly the number of slots
    predicted for the already installed prefix. This count also agrees
    with each corresponding parallel prediction, for any positive number
    of parts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceInstallSkel
  SourceSkelCounters SourcePredictionAssembly SourcePredictionCoverage SourcePredictionCounters
  SourceRecordInstall CachedPending CachedInstallDriver AguaLPendingSourceOrder AguaLPendingSourceRank.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingSourceVisibility.
Import CachedInstallDriver AguaLPendingSourceOrder.
Export AguaLPendingSourceRank.
Local Opaque SourceRecordInstall.immediate Name_mem.

Lemma total_slots ds :
  SourcePredictionAssembly.total (map (fun d => List.length (SourceInstallSkel.predictSlots d)) ds) =
  List.length (concat (map SourceInstallSkel.predictSlots ds)).
Proof.
  unfold SourcePredictionAssembly.total. induction ds as [|d ds IH]; [reflexivity|].
  cbn [map fold_right concat]. rewrite length_app, IH. reflexivity.
Qed.

Lemma rank_counter ds i :
  SourceSkelCounters.predictedEnd (firstn i ds) 0 = rank ds i.
Proof.
  rewrite SourcePredictionCounters.end_spec, total_slots. reflexivity.
Qed.

Lemma take immediate ds start p i :
  install immediate ds start = inr p ->
  exists pre, install immediate (firstn i ds) start = inr pre.
Proof.
  revert start i. induction ds as [|d tail IH]; intros start [|i] Completed.
  - exists start. reflexivity.
  - exists start. reflexivity.
  - exists start. reflexivity.
  - cbn [install] in Completed.
    destruct (declStep immediate start d) as [err|next] eqn:Step; [discriminate|].
    destruct (IH next i Completed) as [pre Earlier].
    exists pre. cbn [firstn install]. rewrite Step. exact Earlier.
Qed.

Lemma before mode fuel pins ds i pre :
  install (SourceRecordInstall.immediate mode fuel pins) (firstn i ds) initial = inr pre ->
  SourceIndex.visibleBelow (environment pre) = rank ds i.
Proof.
  intro Earlier.
  destruct (SourceSkelCounters.install (firstn i ds) mode fuel pins initial pre
    SourceIndexBelow.initial Earlier) as [_ Count].
  exact (eq_trans Count (rank_counter ds i)).
Qed.

Theorem prefix mode fuel pins ds p i :
  install (SourceRecordInstall.immediate mode fuel pins) ds initial = inr p ->
  exists pre, install (SourceRecordInstall.immediate mode fuel pins) (firstn i ds) initial = inr pre /\
    SourceIndex.visibleBelow (environment pre) = rank ds i.
Proof.
  intro Completed. destruct (take _ _ _ _ i Completed) as [pre Earlier].
  exists pre. exact (conj Earlier (before mode fuel pins ds i pre Earlier)).
Qed.

Theorem final_rank mode fuel pins ds p :
  install (SourceRecordInstall.immediate mode fuel pins) ds initial = inr p ->
  SourceIndex.visibleBelow (environment p) = rank ds (List.length ds).
Proof.
  intro Completed. apply (before mode fuel pins ds (List.length ds) p).
  rewrite firstn_all. exact Completed.
Qed.

Theorem member_rank mode fuel pins ds p entry :
  install (SourceRecordInstall.immediate mode fuel pins) ds initial = inr p ->
  In entry (pendingChecks p) ->
  CachedPending.visibility entry = rank ds (CachedPending.position entry).
Proof.
  intros Completed Inside.
  destruct (member _ _ _ _ Completed Inside) as (d & pre & _ & _ & _ & Earlier & View).
  exact (eq_trans View (before mode fuel pins ds _ pre Earlier)).
Qed.

Lemma one_slot d :
  eligible d = true -> List.length (SourceInstallSkel.predictSlots d) = 1.
Proof.
  destruct d; cbn [eligible]; try discriminate; intro; reflexivity.
Qed.

Theorem member_bounds mode fuel pins ds p entry :
  install (SourceRecordInstall.immediate mode fuel pins) ds initial = inr p ->
  In entry (pendingChecks p) ->
  S (CachedPending.visibility entry) = rank ds (S (CachedPending.position entry)) /\
  CachedPending.visibility entry < SourceIndex.visibleBelow (environment p).
Proof.
  intros Completed Inside.
  destruct (member _ _ _ _ Completed Inside) as (d & pre & At & Active & _).
  rewrite (member_rank mode fuel pins ds p entry Completed Inside),
    (final_rank mode fuel pins ds p Completed).
  pose proof (rank_bound ds (S (CachedPending.position entry))) as Bound.
  rewrite (rank_step _ _ _ At), (one_slot d Active) in Bound |- *. lia.
Qed.

Theorem member_assembled mode fuel pins ds p entry hash parts :
  0 < parts -> install (SourceRecordInstall.immediate mode fuel pins) ds initial = inr p ->
  In entry (pendingChecks p) ->
  nth_error (SourcePredictionAssembly.visibility (SourcePredictionAssembly.assemble
    (SourcePredictionCoverage.predictions ds hash parts))) (CachedPending.position entry) =
  Some (CachedPending.visibility entry).
Proof.
  intros Parts Completed Inside.
  destruct (member _ _ _ _ Completed Inside) as (d & pre & At & _).
  assert (Bound : CachedPending.position entry < List.length ds).
  { apply nth_error_Some. rewrite At. discriminate. }
  rewrite (SourcePredictionCounters.counter_at ds hash parts (CachedPending.position entry) Parts Bound), rank_counter.
  rewrite (member_rank mode fuel pins ds p entry Completed Inside). reflexivity.
Qed.

End AguaLPendingSourceVisibility.
Print Assumptions
  AguaLPendingSourceVisibility.rank_counter
  AguaLPendingSourceVisibility.before
  AguaLPendingSourceVisibility.prefix
  AguaLPendingSourceVisibility.final_rank
  AguaLPendingSourceVisibility.member_rank
  AguaLPendingSourceVisibility.member_bounds
  AguaLPendingSourceVisibility.member_assembled.
