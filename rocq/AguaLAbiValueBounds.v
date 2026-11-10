(** The initializer writes exactly the descriptor columns and padded ROM;
    its size is bounded by the ABI's existing table check. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaLTable AguaLTableFacts AguaLAbiLayout AguaLAbiGeometry
  AguaLAbiStores AguaLAbiValueIndices.
Import ListNotations X64Words AguaLTable AguaLTableFacts AguaLAbiLayout AguaLAbiGeometry
  AguaLAbiStores AguaLAbiValueIndices.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLAbiValueBounds.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Lemma div_eight_step n : (n+8)/8=1+n/8.
Proof.
  pose proof (Nat.div_mod n 8 ltac:(lia)); pose proof (Nat.mod_upper_bound n 8 ltac:(lia)).
  pose proof (Nat.div_mod (n+8) 8 ltac:(lia)); pose proof (Nat.mod_upper_bound (n+8) 8 ltac:(lia)); lia.
Qed.
Theorem rom_values_length : forall bs,List.length (romVals bs)=(List.length bs+7)/8.
Proof.
  fix IH 1; intros [|a bs]; [reflexivity|].
  destruct bs as [|b bs]; [reflexivity|].
  destruct bs as [|c bs]; [reflexivity|].
  destruct bs as [|d bs]; [reflexivity|].
  destruct bs as [|e bs]; [reflexivity|].
  destruct bs as [|f bs]; [reflexivity|].
  destruct bs as [|g bs]; [reflexivity|].
  destruct bs as [|h bs]; [reflexivity|].
  change (1+List.length (romVals bs)=(8+List.length bs+7)/8).
  rewrite IH; replace (8+List.length bs+7) with (List.length bs+7+8) by lia; symmetry; apply div_eight_step.
Qed.
Theorem abi_values_size t : 8*List.length (abiVals t)=16+24*(nb t+nw t)+8*romWords t.
Proof. rewrite abi_values_length,rom_values_length; unfold romWords; rewrite <-romLen_eq; lia. Qed.
Theorem abi_values_table_bound t : abiTabOk t=true -> 8*List.length (abiVals t)<=tableSaveEnd t.
Proof. intros _; rewrite abi_values_size; unfold tableSaveEnd; lia. Qed.
Theorem abi_values_address_bound t : abiTabOk t=true ->
  (Z.of_nat (8*List.length (abiVals t))<wordModulus)%Z.
Proof.
  intro Check; pose proof (@abi_values_table_bound t Check) as Bound.
  destruct (@abi_table_checked t Check) as [_ [Table _]].
  assert (Z.of_nat (2^31)=2147483648)%Z as Power by (rewrite Nat2Z.inj_pow; reflexivity).
  unfold wordModulus; lia.
Qed.
Print Assumptions abi_values_address_bound.
End AguaLAbiValueBounds.
