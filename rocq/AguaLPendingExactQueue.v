(** From the physical queue derive the exact sequence of declaration
    indices, without assuming that the rich installer succeeds. In the
    successful case identify the groups too. Visibility is exposed as
    a comparison between the saved word and the incoming source view. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import Syntax SourceIndex CachedPending CachedInstallDriver
  AguaLPendingDecode AguaLPendingRichQueue AguaLPreparedSourceRows
  AguaLPendingSourceOrder AguaLPendingSourceEntry AguaLPendingChoiceSlots AguaLPendingReady.
Import ListNotations AguaLPendingDecode AguaLPendingRichQueue AguaLPreparedSourceRows
  AguaLPendingSourceOrder AguaLPendingSourceEntry CachedInstallDriver.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingExactQueue.

Local Opaque preparedDecls install.

Definition ViewAt immediate ds pc :=
  forall pre, install immediate (firstn (pos pc) ds) initial = inr pre ->
    vis pc = SourceIndex.visibleBelow (environment pre).

Definition projects ds entry :=
  exists d, nth_error ds (CachedPending.position entry) = Some d /\
    from_declaration d = Some (CachedPending.group entry).

Lemma projections ds queue entries :
  aligned ds queue entries ->
  map CachedPending.position entries = map pos queue /\
  Forall (projects ds) entries.
Proof.
  intros [Len Each]. split.
  - apply (@nth_ext nat _ _ 0 (pos defaultPending)).
    + rewrite !map_length. exact Len.
    + intros j Inside. rewrite map_length, Len in Inside.
      destruct (Each j Inside) as (e & E & d & g & _ & _ & _ & Entry).
      rewrite map_nth.
      rewrite (@nth_indep nat (map CachedPending.position entries) j 0
        (CachedPending.position e)) by (rewrite map_length, Len; exact Inside).
      rewrite map_nth, (nth_error_nth _ _ e E), Entry. reflexivity.
  - apply Forall_forall. intros e Member.
    destruct (@In_nth_error _ _ _ Member) as [j E].
    assert (Inside : j < List.length queue).
    { rewrite <- Len. apply nth_error_Some. rewrite E. discriminate. }
    destruct (Each j Inside) as (r & R & d & g & At & Group & _ & Entry).
    rewrite E in R. injection R as Same. subst r. rewrite Entry.
    exists d. exact (conj At Group).
Qed.

Definition key (e : CachedPending.Pending) :=
  (CachedPending.position e, CachedPending.group e).

Lemma group_keys ds xs ys :
  map CachedPending.position xs = map CachedPending.position ys ->
  Forall (projects ds) xs -> Forall (projects ds) ys -> map key xs = map key ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] Same X Y;
    cbn [map] in Same |- *; try discriminate; try reflexivity.
  injection Same as Head Tail.
  inversion X as [|a left First L]; subst.
  inversion Y as [|b right Second R]; subst.
  destruct First as (d & At & Group). destruct Second as (d' & At' & Group').
  rewrite <- Head, At in At'. injection At' as Which. subst d'.
  rewrite Group in Group'. injection Group' as Equal.
  rewrite (IH _ Tail L R). unfold key at 1 2. rewrite Head, Equal. reflexivity.
Qed.

Lemma same_keys immediate ds p entries :
  install immediate ds initial = inr p ->
  map CachedPending.position entries = indices 0 ds ->
  Forall (projects ds) entries -> map key entries = map key (pendingChecks p).
Proof.
  intros Run Order Source.
  apply (group_keys ds); [rewrite (positions _ _ _ Run); exact Order|exact Source|].
  apply Forall_forall. intros e Inside.
  destruct (member _ _ _ _ Run Inside) as (d & pre & At & _ & Group & _).
  exists d. exact (conj At Group).
Qed.

Lemma views immediate ds p queue entries :
  install immediate ds initial = inr p ->
  aligned ds queue entries -> map pos queue = indices 0 ds ->
  (entries = pendingChecks p <-> Forall (ViewAt immediate ds) queue).
Proof.
  intros Run Align Order.
  pose proof (proj1 (projections _ _ _ Align)) as Positions.
  destruct Align as [Len Each]. split.
  - intros Eq. apply Forall_forall. intros pc Inside pre Earlier.
    destruct (@In_nth_error _ _ _ Inside) as [j Here].
    assert (Bound : j < List.length queue).
    { apply nth_error_Some. rewrite Here. discriminate. }
    destruct (Each j Bound) as (e & E & d & g & At & _ & _ & Which).
    rewrite (nth_error_nth _ _ defaultPending Here) in Which.
    rewrite Eq in E.
    destruct (member _ _ _ _ Run (nth_error_In _ _ E))
      as (d' & before & _ & _ & _ & Prefix & Visibility).
    rewrite Which in Prefix, Visibility.
    cbn [CachedPending.position] in Prefix. rewrite Earlier in Prefix.
    injection Prefix as Same. subst before. exact Visibility.
  - intro All. apply (equal_records immediate ds p entries Run (eq_trans Positions Order)).
    apply Forall_forall. intros e Inside.
    destruct (@In_nth_error _ _ _ Inside) as [j E].
    assert (Bound : j < List.length queue).
    { rewrite <- Len. apply nth_error_Some. rewrite E. discriminate. }
    destruct (Each j Bound) as (r & R & d & g & At & Group & _ & Which).
    rewrite E in R. injection R as Same. subst r.
    set (pc := nth j queue defaultPending) in *.
    assert (Active : eligible d = true).
    { assert (Has : In (pos pc) (indices 0 ds)).
      { rewrite <- Order. apply in_map. exact (nth_In queue defaultPending Bound). }
      destruct (proj1 (indices_zero ds _) Has) as (decl & Read & Selected).
      rewrite At in Read. injection Read as Equal. subst decl. exact Selected. }
    destruct (occurrence _ _ _ _ _ Run At Active)
      as (entry & pre & _ & _ & _ & Earlier & _).
    rewrite Which. exists d,pre. split; [exact At|]. split; [exact Group|].
    split; [exact Earlier|].
    exact (proj1 (Forall_forall _ _) All pc (nth_In queue defaultPending Bound) pre Earlier).
Qed.

Theorem exact_selection input user levels base m count queue entries :
  AguaLPendingReady.Prepared input user levels base m count ->
  PendR m queue -> aligned (preparedDecls user) queue entries ->
  let ds := preparedDecls user in
  map CachedPending.position entries = indices 0 ds /\
  forall immediate p, install immediate ds initial = inr p ->
    map key entries = map key (pendingChecks p) /\
    (entries = pendingChecks p <-> Forall (ViewAt immediate ds) queue).
Proof.
  intros Prepared Related Aligned ds.
  pose proof (AguaLPendingChoiceSlots.decoded _ _ _ _ _ _ _ Prepared Related) as Order.
  destruct (projections _ _ _ Aligned) as [Pos Each].
  split; [exact (eq_trans Pos Order)|].
  intros immediate p Run.
  exact (conj (same_keys _ _ _ _ Run (eq_trans Pos Order) Each)
    (views _ _ _ _ _ Run Aligned Order)).
Qed.

End AguaLPendingExactQueue.
Print Assumptions AguaLPendingExactQueue.exact_selection.
