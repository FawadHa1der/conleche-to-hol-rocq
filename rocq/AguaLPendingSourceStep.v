(** Source valueStep is selected exactly at the ordered positions. For
    installed entries the selected action also succeeds at the actual
    before-push environment and returns the recorded value group. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreNative SourceIndex SourcePins SourceTrustStage
  SourceCheckerSplit CachedState CachedIndexedValues CachedPending CachedInstallDriver
  SourceValueInstall AguaLPendingRichQueue AguaLPendingSourceOrder.
Import ListNotations.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingSourceStep.
Import BlockInstallation CachedInstallDriver AguaLPendingSourceOrder.
Local Opaque Name_mem SourceValueInstall.guards CachedIndexedValues.header.

Theorem eligible_at fe d :
  eligible d = true <-> exists r, SourceValueInstall.valueStep fe d = Some r.
Proof.
  destruct d as [cv|cv v hint|cv v|cv v|kind|block np|kind cv];
    cbn [eligible SourceValueInstall.valueStep].
  - split; [discriminate|intros [r Bad]; discriminate].
  - destruct (Name_mem (cv_name cv) CoreNative.CoreNative.natOpNames ||
              Name_mem (cv_name cv) CoreNative.CoreNative.natDivModNames).
    + split; [discriminate|intros [r Bad]; discriminate].
    + split; [intro; eexists; reflexivity|intro; reflexivity].
  - split; [intro; eexists; reflexivity|intro; reflexivity].
  - destruct (Name_mem (cv_name cv) SourceTrustStage.SourceTrustStage.reduceOpNames).
    + split; [discriminate|intros [r Bad]; discriminate].
    + split; [intro; eexists; reflexivity|intro; reflexivity].
  - split; [discriminate|intros [r Bad]; discriminate].
  - split; [discriminate|intros [r Bad]; discriminate].
  - split; [discriminate|intros [r Bad]; discriminate].
Qed.

Lemma selected_group fe d ci g :
  SourceValueInstall.valueStep fe d = Some (ret (ci,g)) ->
  AguaLPendingRichQueue.from_declaration d = Some g.
Proof.
  destruct d as [cv|cv v hint|cv v|cv v|kind|block np|kind cv];
    cbn [SourceValueInstall.valueStep]; try discriminate.
  - destruct (Name_mem (cv_name cv) CoreNative.CoreNative.natOpNames ||
              Name_mem (cv_name cv) CoreNative.CoreNative.natDivModNames); [discriminate|].
    destruct (SourceValueInstall.guards fe cv v) as [err|u]; [discriminate|].
    intro Result. inversion Result. reflexivity.
  - destruct (CachedIndexedValues.header fe cv) as [err|u]; [discriminate|].
    intro Result. inversion Result. reflexivity.
  - destruct (Name_mem (cv_name cv) SourceTrustStage.SourceTrustStage.reduceOpNames); [discriminate|].
    destruct (SourceValueInstall.guards fe cv v) as [err|u]; [discriminate|].
    intro Result. inversion Result. reflexivity.
Qed.

Lemma selected_success immediate pre d next :
  declStep immediate pre d = inr next -> eligible d = true ->
  exists ci g, SourceValueInstall.valueStep (environment pre) d = Some (ret (ci,g)) /\
    AguaLPendingRichQueue.from_declaration d = Some g.
Proof.
  intros Step Active.
  destruct (proj1 (eligible_at (environment pre) d) Active) as [r Selected].
  pose proof (SourceValueInstall.serial immediate (position pre) (environment pre)
    (pendingChecks pre) d r Selected) as Serial.
  unfold declStep in Step. destruct (SourcePins.andPinOk d); [|discriminate].
  unfold SourceValueInstall.drop in Serial.
  destruct (step immediate (position pre) (environment pre) (pendingChecks pre) d CachedState.empty)
    as [err|[[fe pend] st]]; [discriminate|].
  destruct r as [err|[ci g]].
  - discriminate Serial.
  - exists ci, g. split; [exact Selected|exact (selected_group _ _ _ _ Selected)].
Qed.

Lemma at_prefix immediate ds start final i d pre :
  install immediate ds start = inr final -> nth_error ds i = Some d ->
  install immediate (firstn i ds) start = inr pre ->
  exists next, declStep immediate pre d = inr next.
Proof.
  revert start i. induction ds as [|head tail IH]; intros start i Run At Prefix.
  - destruct i; discriminate.
  - cbn [install] in Run.
    destruct (declStep immediate start head) as [err|next] eqn:Step; [discriminate|].
    destruct i as [|i].
    + cbn [nth_error] in At. injection At as Same. subst d.
      cbn [firstn install] in Prefix. injection Prefix as Same. subst pre.
      exists next. exact Step.
    + cbn [firstn install] in Prefix. rewrite Step in Prefix.
      exact (IH next i Run At Prefix).
Qed.

Theorem member_success immediate ds p entry :
  install immediate ds initial = inr p -> In entry (pendingChecks p) ->
  exists d pre ci, nth_error ds (CachedPending.position entry) = Some d /\
    install immediate (firstn (CachedPending.position entry) ds) initial = inr pre /\
    CachedPending.visibility entry = SourceIndex.visibleBelow (environment pre) /\
    SourceValueInstall.valueStep (environment pre) d = Some (ret (ci, CachedPending.group entry)).
Proof.
  intros Run Inside.
  destruct (member _ _ _ _ Run Inside) as (d & pre & At & Active & Group & Prefix & Vis).
  destruct (at_prefix _ _ _ _ _ _ _ Run At Prefix) as [next Step].
  destruct (selected_success _ _ _ _ Step Active) as (ci & g & Selected & Same).
  rewrite Group in Same. injection Same as Equal. subst g.
  exists d, pre, ci. exact (conj At (conj Prefix (conj Vis Selected))).
Qed.

End AguaLPendingSourceStep.
Print Assumptions
  AguaLPendingSourceStep.eligible_at
  AguaLPendingSourceStep.selected_success
  AguaLPendingSourceStep.member_success.
