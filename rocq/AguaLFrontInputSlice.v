(** Exact agreement of physical interval slicing and the source parser's
    bounded input suffix. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArrayMemory AguaLFrontInputList.
Import X64Words AguaL AguaLArrayMemory AguaLFrontInputList.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInputSlice.
Definition frontSlice m ending index:=
  firstn(Z.to_nat(U ending-U index))(skipZ(bytes m 243)(U index)).
Definition frontRemaining m ending index:=
  skipn(Z.to_nat(U index))(firstn(Z.to_nat(U ending))(frontInput m)).
Local Opaque word byte U W B UB.
Theorem front_remaining_slice m ending index :
  frontRemaining m ending index=map(fun b=>Z.to_nat(UB b))(frontSlice m ending index).
Proof.
  unfold frontRemaining,frontSlice,frontInput.
  rewrite skipn_firstn_comm,skipn_map,firstn_map.
  rewrite Z2Nat.inj_sub by apply(U_range _).
  assert(Skip:skipZ(bytes m 243)(U index)=skipn(Z.to_nat(U index))(bytes m 243)).
  { replace(U index)with(Z.of_nat(Z.to_nat(U index)))by(rewrite Z2Nat.id by apply(U_range _);reflexivity).
    rewrite skipZ_nat,Nat2Z.id;reflexivity. }
  rewrite Skip;reflexivity.
Qed.
Theorem front_remaining_length m ending index :
  U index<=U ending -> U ending<=Z.of_nat(List.length(bytes m 243)) ->
  Z.of_nat(List.length(frontRemaining m ending index))=U ending-U index.
Proof.
  intros Order End;unfold frontRemaining,frontInput;rewrite length_skipn,length_firstn,length_map.
  rewrite Nat.min_l by(pose proof(U_range ending);lia).
  pose proof(U_range ending);pose proof(U_range index);lia.
Qed.
Theorem front_remaining_bytes m other ending index :
  bytes m 243=bytes other 243 -> frontRemaining m ending index=frontRemaining other ending index.
Proof. intro Same;unfold frontRemaining,frontInput;rewrite Same;reflexivity. Qed.
Print Assumptions front_remaining_slice.
End AguaLFrontInputSlice.
