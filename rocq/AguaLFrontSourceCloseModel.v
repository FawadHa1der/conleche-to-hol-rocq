(** Complete finite execution refinement of the actual optimized closing
    scanner to the source scanner, with no additional lookahead room. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontHasEscapeSlice
  AguaLFrontEscapeRun AguaLFrontStrCloseCode AguaLFrontSourceCloseEquation
  AguaLFrontSourceCloseScan AguaLFrontSourceCloseTail ScanCursorStringEnd.
Import X64Words AguaL AguaLFrontInputList AguaLFrontHasEscapeSlice AguaLFrontEscapeRun
  AguaLFrontStrCloseCode AguaLFrontSourceCloseEquation AguaLFrontSourceCloseScan AguaLFrontSourceCloseTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceCloseModel.
Local Opaque word byte U W B UB add sub escapeScan.
Theorem str_close_source_model fuel m index value :
  Z.of_nat(List.length(bytes m 243))<wordModulus ->
  strCloseModel fuel m stringCloseClasses index=Some value ->
  value=W(Z.of_nat(ScanCursorStringEnd.strClose(frontInput m)(Z.to_nat(U index)))).
Proof.
  revert index value;induction fuel as[|fuel IH];intros index value Size Run;[discriminate|].
  cbn[strCloseModel]in Run;destruct(U index<?U(len8 m 243))eqn:Before.
  - apply Z.ltb_lt in Before.
    pose proof(source_close_scan m index Size ltac:(lia))as Prefix.
    pose proof(source_close_tail m(escapeScan m stringCloseClasses(len8 m 243)index)Size
      (source_close_scan_stop m index Size ltac:(lia)))as Tail.
    unfold strCloseStepModel in Run;destruct(strCloseTailModel m(escapeScan m stringCloseClasses(len8 m 243)index))as[result|next]eqn:Step.
    + inversion Run;subst value;rewrite Prefix;exact Tail.
    + rewrite(IH next value Size Run),Prefix,Tail;reflexivity.
  - apply Z.ltb_ge in Before;inversion Run;subst value.
    rewrite input_length_word in Before by exact Size.
    rewrite source_close_equation.
    assert(Outside:(List.length(frontInput m)<=Z.to_nat(U index))%nat).
    { unfold frontInput;rewrite length_map;pose proof(U_range index);lia. }
    rewrite(proj2(Nat.ltb_ge _ _)Outside);reflexivity.
Qed.
Print Assumptions str_close_source_model.
End AguaLFrontSourceCloseModel.
