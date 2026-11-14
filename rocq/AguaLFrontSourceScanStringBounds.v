(** Actual closing-quote results discharge the validator's interval and
    four-byte lookahead premises from the enclosing input-size bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontUtf8Advance ScanCursorStringEnd.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice AguaLFrontUtf8Advance.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceScanStringBounds.
Local Opaque word byte U W add eqb.
Lemma string_start_unsigned m index : U index<Z.of_nat(List.length(bytes m 243)) ->
  Z.of_nat(List.length(bytes m 243))<wordModulus -> U(add index(W 1))=U index+1.
Proof. intros Before Size;apply utf8_advance_unsigned;lia. Qed.
Theorem string_close_bounds m index ending :
  U index<Z.of_nat(List.length(bytes m 243)) -> Z.of_nat(List.length(bytes m 243))+4<wordModulus ->
  ending=W(Z.of_nat(ScanCursorStringEnd.strClose(frontInput m)(Z.to_nat(U(add index(W 1)))))) ->
  eqb ending(W 0)=false ->
  U(add index(W 1))<=U ending /\ U ending<Z.of_nat(List.length(bytes m 243)) /\ U ending+4<wordModulus.
Proof.
  intros Before Size Value Nonzero.
  assert(Close:ScanCursorStringEnd.strClose(frontInput m)(Z.to_nat(U(add index(W 1))))<>0%nat).
  { intro Zero;rewrite Zero in Value;change(W(Z.of_nat 0))with(W 0)in Value;subst ending;
    rewrite X64Words.eqb_refl in Nonzero;discriminate. }
  pose proof(ScanCursorStringEnd.strClose_bounds _ _ Close)as[Start End].
  assert(InputLength:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply map_length).
  rewrite InputLength in End;rewrite Value.
  rewrite word_constant_value by lia;pose proof(U_range(add index(W 1)));lia.
Qed.
Theorem string_body_slice m index ending :
  frontRemaining m ending(add index(W 1))=
    firstn(Z.to_nat(U ending)-Z.to_nat(U(add index(W 1))))(skipn(Z.to_nat(U(add index(W 1))))(frontInput m)).
Proof. unfold frontRemaining;apply skipn_firstn_comm. Qed.
Print Assumptions string_close_bounds.
End AguaLFrontSourceScanStringBounds.
