(** Compare any recorded queue to the source installer using its exact
    positions, source declaration groups and before-push visibility. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedPending CachedInstallDriver
  AguaLPendingRichQueue AguaLPendingSourceOrder.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingSourceEntry.
Import CachedInstallDriver AguaLPendingSourceOrder.

Theorem exact_entry immediate ds p i d pre g :
  install immediate ds initial = inr p ->
  nth_error ds i = Some d -> eligible d = true ->
  install immediate (firstn i ds) initial = inr pre ->
  AguaLPendingRichQueue.from_declaration d = Some g ->
  In (CachedPending.mkPending g i (SourceIndex.visibleBelow (environment pre))) (pendingChecks p).
Proof.
  intros Run At Active Prefix Group.
  destruct (occurrence _ _ _ _ _ Run At Active)
    as (entry & before & Inside & Pos & Recorded & Earlier & Vis).
  rewrite Prefix in Earlier. injection Earlier as Same. subst before.
  rewrite Group in Recorded. injection Recorded as Same. subst g.
  rewrite <- Pos, <- Vis. destruct entry. exact Inside.
Qed.

Definition matches immediate ds entry :=
  exists d pre, nth_error ds (CachedPending.position entry) = Some d /\
    AguaLPendingRichQueue.from_declaration d = Some (CachedPending.group entry) /\
    install immediate (firstn (CachedPending.position entry) ds) initial = inr pre /\
    CachedPending.visibility entry = SourceIndex.visibleBelow (environment pre).

Lemma matches_unique immediate ds x y :
  matches immediate ds x -> matches immediate ds y ->
  CachedPending.position x = CachedPending.position y -> x = y.
Proof.
  intros (d & pre & At & Group & Prefix & Vis) (d' & pre' & At' & Group' & Prefix' & Vis') Pos.
  rewrite <- Pos in At', Prefix'. rewrite At in At'. injection At' as Same. subst d'.
  rewrite Prefix in Prefix'. injection Prefix' as Same. subst pre'.
  rewrite Group in Group'. injection Group' as SameGroup.
  assert (SameVis : CachedPending.visibility x = CachedPending.visibility y)
    by (rewrite Vis, Vis'; reflexivity).
  destruct x as [g i v], y as [h j w].
  cbn [CachedPending.group] in SameGroup.
  cbn [CachedPending.visibility] in SameVis.
  cbn [CachedPending.position] in Pos. subst h j w. reflexivity.
Qed.

Lemma by_positions immediate ds xs ys :
  map CachedPending.position xs = map CachedPending.position ys ->
  Forall (matches immediate ds) xs -> Forall (matches immediate ds) ys -> xs = ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] Positions Left Right;
    cbn [map] in Positions; try discriminate; try reflexivity.
  inversion Left as [|a tail X RestX]; subst.
  inversion Right as [|b rest Y RestY]; subst.
  injection Positions as Head Tail.
  rewrite (matches_unique _ _ _ _ X Y Head), (IH _ Tail RestX RestY). reflexivity.
Qed.

Theorem equal_records immediate ds p records :
  install immediate ds initial = inr p ->
  map CachedPending.position records = indices 0 ds ->
  Forall (matches immediate ds) records ->
  records = pendingChecks p.
Proof.
  intros Run Positions Each.
  apply (by_positions immediate ds); [rewrite (positions _ _ _ Run); exact Positions|exact Each|].
  apply Forall_forall. intros entry Inside.
  destruct (member _ _ _ _ Run Inside) as (d & pre & At & _ & Group & Prefix & Vis).
  exists d, pre. exact (conj At (conj Group (conj Prefix Vis))).
Qed.

End AguaLPendingSourceEntry.
Print Assumptions
  AguaLPendingSourceEntry.exact_entry
  AguaLPendingSourceEntry.matches_unique
  AguaLPendingSourceEntry.equal_records.
