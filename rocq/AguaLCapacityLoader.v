(** The actual ABI loader discharges cap_check's word-size premise for every
    array, including arrays outside the finite compiler table. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLAbiGeometry AguaLAbiInitialHeap
  AguaLCapacity AguaLCapacityStage.
Import X64Words AguaLAbiLayout AguaLAbiGeometry AguaLAbiInitialHeap
  AguaLCapacity AguaLCapacityStage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCapacityLoader.
Local Opaque abiWords Nat.pow.

Theorem initial_capacity_fit t input pins slots : abiTabOk t=true ->
  CapacityFits slots (initialHeap t input pins).
Proof.
  intros Check a Member.
  change (Z.of_nat (List.length (repeat (W 0) (abiSz t a))) < wordModulus).
  rewrite repeat_length.
  pose proof (@abi_size_bound t a Check) as Bound; apply Nat2Z.inj_le in Bound.
  rewrite abi_words_value in Bound; unfold wordModulus; lia.
Qed.

Theorem global_capacity_fit m g v slots : CapacityFits slots m ->
  CapacityFits slots (AguaL.setGlobal m g v).
Proof. exact (fun H => H). Qed.

Theorem mode_initial_capacity_fit t input pins slots mode value : abiTabOk t=true ->
  CapacityFits slots (AguaL.setGlobal (initialHeap t input pins) mode value).
Proof. intro Check; apply global_capacity_fit,initial_capacity_fit,Check. Qed.

Print Assumptions initial_capacity_fit.
End AguaLCapacityLoader.
