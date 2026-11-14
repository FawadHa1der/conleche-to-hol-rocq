(** Complete optimized finite validator model equals source UTF8 validity,
    accounting for every skipped ASCII byte and decoded character. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontEscapeRun AguaLFrontEscapeRunFacts
  AguaLFrontUtf8ValidCode AguaLFrontSourceAsciiScan AguaLFrontSourceUtf8ValidTail Scan.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontEscapeRun AguaLFrontEscapeRunFacts
  AguaLFrontUtf8ValidCode AguaLFrontSourceAsciiScan AguaLFrontSourceUtf8ValidTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUtf8ValidModel.
Local Opaque word byte U W add sub escapeScan utf8ValidTailModel.
Theorem utf8_valid_source_model fuel m index ending value :
  U ending<=Z.of_nat(List.length(bytes m 243)) -> U ending+4<wordModulus ->
  utf8ValidModel fuel m asciiClasses index ending=Some value ->
  value=if Scan.validUTF8(frontRemaining m ending index)then W 1 else W 0.
Proof.
  revert index value;induction fuel as[|fuel IH];intros index value End Room Run;[discriminate|].
  cbn[utf8ValidModel]in Run;destruct(U index<?U ending)eqn:Before.
  - apply Z.ltb_lt in Before.
    pose proof(escape_scan_bounds m asciiClasses ending index ltac:(lia))as Bounds.
    pose proof(source_ascii_scan m ending index ltac:(lia))as Prefix.
    pose proof(source_utf8_valid_tail m(escapeScan m asciiClasses ending index)ending ltac:(lia)End Room)as Tail.
    unfold utf8ValidStepModel in Run;destruct(utf8ValidTailModel m(escapeScan m asciiClasses ending index)ending)as[result|next]eqn:Step.
    + inversion Run;subst value;rewrite Prefix;exact Tail.
    + destruct Tail as[Next Same];rewrite(IH next value End Room Run),Prefix,Same;reflexivity.
  - apply Z.ltb_ge in Before;inversion Run;subst value.
    assert(Empty:frontRemaining m ending index=[]).
    { unfold frontRemaining;apply skipn_all2;rewrite length_firstn.
      pose proof(Nat.le_min_l(Z.to_nat(U ending))(List.length(AguaLFrontInputList.AguaLFrontInputList.frontInput m)));
        pose proof(U_range index);pose proof(U_range ending);lia. }
    rewrite Empty;reflexivity.
Qed.
Print Assumptions utf8_valid_source_model.
End AguaLFrontSourceUtf8ValidModel.
