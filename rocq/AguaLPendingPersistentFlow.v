(** Intermediate frame certificates for the ordered successful calls,
    including the actual theorem guard and the final defeq. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLIwResetGraph
  AguaLEnvRec AguaLEnvPromoteCv AguaLPendingValueCalls AguaLPendingWorkerOrder
  AguaLPendingPersistentCode AguaLPendingPersistentFrame AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset AguaLEnvRec
  AguaLPendingValueCalls AguaLPendingWorkerOrder
  AguaLPendingPersistentCode AguaLPendingPersistentFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingPersistentFlow.
Local Opaque AguaCheckerSourceProgram exec invoke run iwResetMemory.
Local Notation P := AguaCheckerSourceProgram.

Lemma reset m : Frame m (iwResetMemory m).
Proof.
  split.
  - intros i Seen. apply AguaLIwResetGraph.controls. intro Same. subst i. discriminate.
  - intros a Seen. apply AguaLIwResetGraph.arrays. intro Same.
    apply (f_equal arr) in Same. change (a = 1%nat) in Same. subst a. discriminate.
Qed.
Lemma call k name args m values after :
  active name = true -> push name = false -> opened m ->
  run P k name args m = Ok (values,after) -> Frame m after.
Proof.
  intros Allowed Ordinary Flag Run.
  exact (invoke_frame _ _ name args (State m (localsInit [])) values (State after (localsInit []))
    AguaLPendingPersistentCode.checked (exec_sound _ k AguaLPendingPersistentCode.checked) Allowed ltac:(rewrite Ordinary;discriminate) Flag
    (AguaLEnvPromoteCv.from_run _ _ _ _ _ _ Run)).
Qed.
Lemma branch k v g group f :
  opened (normalized f) -> AguaLPendingWorkerOrder.guard k v g group f ->
  Frame (normalized f) (guarded f).
Proof.
  intros Start Branch. unfold AguaLPendingWorkerOrder.guard in Branch.
  destruct (theorem_kind (vgKind group)).
  - destruct Branch as (pin & pinned & reply & compared & checked & Pin & Eq & _ & Guard).
    pose proof (call k "pin_word" _ _ _ _ eq_refl eq_refl Start Pin) as A.
    pose proof (call k "lvl_eq_c" _ _ _ _ eq_refl eq_refl (flag _ _ A Start) Eq) as B.
    pose proof (compose _ _ _ A B) as Pre.
    exact (compose _ _ _ Pre (call k "install_value_guards" _ _ _ _ eq_refl eq_refl
      (flag _ _ Pre Start) Guard)).
  - rewrite Branch. apply same.
Qed.
Theorem stages k v g group m t f :
  opened m -> Ordered k v g group m t f ->
  Frame m (iwResetMemory m) /\
  Frame (iwResetMemory m) (inferred f) /\ Frame (inferred f) (normalized f) /\
  Frame (normalized f) (guarded f) /\ Frame (guarded f) (compared f) /\
  Frame (compared f) t.
Proof.
  intros Start (_ & _ & _ & _ & Types & Sort & _ & _ & Guard & Bodies & Check & _).
  pose proof (reset m) as A.
  pose proof (call (inner f) "infer" _ _ _ _ eq_refl eq_refl (flag _ _ A Start) Types) as B.
  pose proof (flag _ _ B (flag _ _ A Start)) as Inferred.
  pose proof (call (depth f) "whnf" _ _ _ _ eq_refl eq_refl Inferred Sort) as C.
  pose proof (flag _ _ C Inferred) as Normalized.
  pose proof (branch _ _ _ _ _ Normalized Guard) as D.
  pose proof (flag _ _ D Normalized) as Guarded.
  pose proof (call (inner f) "infer" _ _ _ _ eq_refl eq_refl Guarded Bodies) as E.
  pose proof (call (inner f) "defeq" _ _ _ _ eq_refl eq_refl (flag _ _ E Guarded) Check) as F.
  exact (conj A (conj B (conj C (conj D (conj E F))))).
Qed.
Theorem through_defeq k v g group m t f :
  opened m -> Ordered k v g group m t f -> Frame m t.
Proof.
  intros Start Flow. destruct (stages _ _ _ _ _ _ _ Start Flow) as (A & B & C & D & E & F).
  exact (compose _ _ _ (compose _ _ _ (compose _ _ _ (compose _ _ _ (compose _ _ _ A B) C) D) E) F).
Qed.

End AguaLPendingPersistentFlow.
Print Assumptions AguaLPendingPersistentFlow.stages AguaLPendingPersistentFlow.through_defeq.
