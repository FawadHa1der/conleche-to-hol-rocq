(** Array capacities survive all actual L instructions, including recursive
    calls, loops and bulk stores.  This reuses the complete source size theorem
    already needed by the compiler's bounds analysis. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLCapacityWords AguaLCapacity AguaLCapacityStage.
Import X64Words AguaL AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLCapacityWords AguaLCapacity AguaLCapacityStage.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCapacityPreserved.

Lemma capacity_fit_sizes slots s t : SameSizes s t ->
  CapacityFits slots (heap s) -> CapacityFits slots (heap t).
Proof. intros [_ Sizes] Fit a Member; rewrite Sizes; apply Fit,Member. Qed.

Lemma capacities_sizes slots s t : SameSizes s t ->
  CapacitiesN slots (heap s) -> CapacitiesN slots (heap t).
Proof.
  intros [_ Sizes] [Slots Tail]; split.
  - apply Forall_forall; intros x Member.
    apply Forall_forall with (x:=x) in Slots; [|exact Member].
    unfold CapacitySlotN in *; rewrite Sizes; exact Slots.
  - unfold CapacityTailN in *; rewrite !Sizes; exact Tail.
Qed.

Theorem capacity_call_preserved slots p fuel name args s values t :
  invoke p (exec p fuel) name args s=Ok (values,t) ->
  CapacitiesN slots (heap s) -> CapacitiesN slots (heap t).
Proof.
  intros Run Bounds; apply capacities_sizes with (s:=s); [|exact Bounds].
  exact (proj2 (@invoke_sizes p (exec p fuel) name args values s t (fsound_exec p fuel) Run)).
Qed.

Theorem capacity_fit_call_preserved slots p fuel name args s values t :
  invoke p (exec p fuel) name args s=Ok (values,t) ->
  CapacityFits slots (heap s) -> CapacityFits slots (heap t).
Proof.
  intros Run Bounds; apply capacity_fit_sizes with (s:=s); [|exact Bounds].
  exact (proj2 (@invoke_sizes p (exec p fuel) name args values s t (fsound_exec p fuel) Run)).
Qed.

Print Assumptions capacity_call_preserved.
End AguaLCapacityPreserved.
