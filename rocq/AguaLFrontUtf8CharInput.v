(** Exact reached physical reads and nonwrapping offsets of utf8_char.
    The four-byte headroom is the explicit upstream Utf8Link premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputSlice
  AguaLFrontInputSliceRead AguaLFrontUtf8CharModel.
Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputSlice
  AguaLFrontInputSliceRead AguaLFrontUtf8CharModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8CharInput.
Local Opaque word byte U W B UB add sub.
Lemma utf8_input_byte_value m index : U(utf8InputByte m index)=UB(getD(B 0)(bytes m 243)(U index)).
Proof.
  unfold utf8InputByte;apply word_constant_value;pose proof(UB_range(getD(B 0)(bytes m 243)(U index)));unfold wordModulus;lia.
Qed.
Lemma utf8_char_offset index ending n : U index<U ending -> U ending+4<wordModulus -> 0<=n<=3 ->
  U(add index(W n))=U index+n.
Proof.
  intros Order Room Offset;rewrite add_unsigned,word_constant_value by(unfold wordModulus;lia).
  apply Z.mod_small;pose proof(U_range index);lia.
Qed.
Lemma utf8_char_input m index ending n : U index<U ending -> U ending+4<wordModulus ->
  (n<=3)%nat -> (n<List.length(frontRemaining m ending index))%nat ->
  U(utf8InputByte m(add index(W(Z.of_nat n))))=Z.of_nat(nth n(frontRemaining m ending index)0%nat).
Proof.
  intros Order Room Offset Inside;rewrite utf8_input_byte_value,(utf8_char_offset index ending(Z.of_nat n))by lia.
  rewrite(front_remaining_at m ending index n Inside),Z2Nat.id by apply(UB_range _);reflexivity.
Qed.
Lemma utf8_char_input_first m index ending : (0<List.length(frontRemaining m ending index))%nat ->
  U(utf8InputByte m index)=Z.of_nat(nth 0(frontRemaining m ending index)0%nat).
Proof.
  intro Inside;rewrite utf8_input_byte_value,(front_remaining_at m ending index 0 Inside).
  change(Z.of_nat 0)with 0;rewrite Z.add_0_r,Z2Nat.id by apply(UB_range _);reflexivity.
Qed.
Lemma utf8_char_input_bound m index ending : Forall(fun n=>(n<256)%nat)(frontRemaining m ending index).
Proof.
  rewrite front_remaining_slice;apply Forall_map;apply Forall_forall;intros b Member;pose proof(UB_range b);lia.
Qed.
Lemma utf8_char_guard m index ending n : U index<U ending ->
  U ending<=Z.of_nat(List.length(bytes m 243)) -> U ending+4<wordModulus -> (n<=3)%nat ->
  (U ending<=?U(add index(W(Z.of_nat n))))=Nat.leb(List.length(frontRemaining m ending index))n.
Proof.
  intros Order End Room Offset;rewrite(utf8_char_offset index ending(Z.of_nat n))by lia.
  pose proof(front_remaining_length m ending index ltac:(lia)End)as Length.
  destruct(U ending<=?U index+Z.of_nat n)eqn:Z;destruct(Nat.leb(List.length(frontRemaining m ending index))n)eqn:N;try reflexivity;
    apply Z.leb_le in Z||apply Z.leb_gt in Z;apply Nat.leb_le in N||apply Nat.leb_gt in N;lia.
Qed.
Print Assumptions utf8_char_input.
End AguaLFrontUtf8CharInput.
