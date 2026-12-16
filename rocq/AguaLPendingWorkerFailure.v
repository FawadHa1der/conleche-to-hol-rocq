(** Localize a failing source walk to the first fresh check. The
    returned error stores the declaration position, not the queue index. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex CachedState CachedPending.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerFailure.
Local Opaque CachedPending.check CachedState.empty.

Definition First mode fe entries j entry reason :=
  nth_error entries j = Some entry /\
  CachedPending.walk mode fe (firstn j entries) = inr tt /\
  CachedPending.check mode fe entry CachedState.empty = inl reason.

Lemma locate mode fe entries : forall error,
  CachedPending.walk mode fe entries = inl error ->
  exists j entry reason,
    First mode fe entries j entry reason /\
    error = CachedPending.CheckFailure reason (CachedPending.position entry).
Proof.
  induction entries as [|head tail IH]; intros error Run; cbn [CachedPending.walk] in Run.
  - discriminate Run.
  - destruct (CachedPending.fresh mode fe head) as [why|u] eqn:At.
    + unfold CachedPending.fresh in At.
      destruct (CachedPending.check mode fe head CachedState.empty)
        as [reason|pair] eqn:Fail; [|discriminate At].
      injection At as Eq. subst why. injection Run as Eq. subst error.
      exists 0,head,reason. split; [|reflexivity].
      split; [reflexivity|]. split; [reflexivity|exact Fail].
    + destruct (IH error Run) as (j & entry & reason & [Found [Prefix Fail]] & Eq).
      exists (Datatypes.S j),entry,reason. split; [|exact Eq].
      split; [exact Found|]. split; [|exact Fail].
      cbn [firstn CachedPending.walk]. rewrite At. exact Prefix.
Qed.

Lemma report mode fe entries : forall j entry reason,
  First mode fe entries j entry reason ->
  CachedPending.walk mode fe entries =
    inl (CachedPending.CheckFailure reason (CachedPending.position entry)).
Proof.
  induction entries as [|head tail IH]; intros j entry reason (Found & Prefix & Fail).
  - destruct j; discriminate Found.
  - destruct j as [|j].
    + cbn [nth_error] in Found. injection Found as Eq. subst entry.
      cbn [CachedPending.walk]. unfold CachedPending.fresh. rewrite Fail. reflexivity.
    + cbn [firstn CachedPending.walk] in Prefix. cbn [CachedPending.walk].
      destruct (CachedPending.fresh mode fe head) as [error|u]; [discriminate Prefix|].
      exact (IH j entry reason (conj Found (conj Prefix Fail))).
Qed.

Lemma unique mode fe entries : forall j entry reason k other cause,
  First mode fe entries j entry reason -> First mode fe entries k other cause ->
  j = k /\ entry = other /\ reason = cause.
Proof.
  induction entries as [|head tail IH].
  - intros j entry reason k other cause [Found _]. destruct j; discriminate Found.
  - intros j entry reason k other cause (Found & Prefix & Fail) (At & Before & Stop).
    destruct j as [|j], k as [|k]; cbn [nth_error] in Found,At.
    + injection Found as Eq. subst entry. injection At as Eq. subst other.
      rewrite Fail in Stop. injection Stop as Eq. subst cause. repeat split.
    + injection Found as Eq. subst entry.
      cbn [firstn CachedPending.walk] in Before. unfold CachedPending.fresh in Before.
      rewrite Fail in Before. discriminate Before.
    + injection At as Eq. subst other.
      cbn [firstn CachedPending.walk] in Prefix. unfold CachedPending.fresh in Prefix.
      rewrite Stop in Prefix. discriminate Prefix.
    + cbn [firstn CachedPending.walk] in Prefix,Before.
      destruct (CachedPending.fresh mode fe head) as [error|u]; [discriminate Prefix|].
      destruct (IH j entry reason k other cause (conj Found (conj Prefix Fail))
        (conj At (conj Before Stop))) as [Same Pair].
      split; [exact (f_equal Datatypes.S Same)|exact Pair].
Qed.
End AguaLPendingWorkerFailure.
Print Assumptions AguaLPendingWorkerFailure.locate AguaLPendingWorkerFailure.report
  AguaLPendingWorkerFailure.unique.
