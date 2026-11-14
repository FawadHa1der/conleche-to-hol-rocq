(** A reached physical input byte is exactly the head of the source
    window. Moving one byte extends the raw prefix by that byte. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontInputIntervals
  AguaLFrontUtf8CharModel AguaLFrontUtf8CharInput AguaLFrontUtf8Advance.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontInputIntervals
  AguaLFrontUtf8CharModel AguaLFrontUtf8CharInput AguaLFrontUtf8Advance.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInputByteStep.
Local Opaque word byte U W B UB add.
Theorem front_remaining_head m ending index :
  U index<U ending -> U ending<=Z.of_nat(List.length(bytes m 243)) ->
  frontRemaining m ending index=Z.to_nat(U(utf8InputByte m index))::frontRemaining m ending(add index(W 1)).
Proof.
  intros Before End;pose proof(front_remaining_length m ending index ltac:(lia)End)as Length.
  pose proof(utf8_char_input_first m index ending ltac:(lia))as Byte.
  rewrite front_remaining_advance by(pose proof(U_range ending);lia).
  change(Z.to_nat 1)with 1%nat;destruct(frontRemaining m ending index)as[|c rest];cbn[List.length nth]in Length,Byte;[lia|].
  rewrite Byte,Nat2Z.id;reflexivity.
Qed.
Theorem front_prefix_byte m ending index start :
  U start<=U index -> U index<U ending -> U ending<=Z.of_nat(List.length(bytes m 243)) ->
  frontRemaining m(add index(W 1))start=
    frontRemaining m index start++[Z.to_nat(U(utf8InputByte m index))].
Proof.
  intros Start Before End.
  assert(Next:U(add index(W 1))=U index+1)by(apply utf8_advance_unsigned;pose proof(U_range ending);lia).
  rewrite(front_remaining_split m start index(add index(W 1)))by lia.
  f_equal.
  pose proof(front_remaining_length m(add index(W 1))index ltac:(lia)ltac:(lia))as Length.
  pose proof(utf8_char_input_first m index(add index(W 1))ltac:(lia))as Byte.
  rewrite Next in Length;destruct(frontRemaining m(add index(W 1))index)as[|c rest];cbn[List.length nth]in Length,Byte;[lia|].
  assert(Empty:rest=[]). { apply length_zero_iff_nil;lia. }
  subst rest;rewrite Byte,Nat2Z.id;reflexivity.
Qed.
Print Assumptions front_prefix_byte.
End AguaLFrontInputByteStep.
