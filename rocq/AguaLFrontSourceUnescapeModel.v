(** Complete finite validating model equals decoding escapes followed by
    the source UTF8 validator. Both failures and successes are covered. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontInputSliceRead AguaLFrontUtf8ValidCode
  AguaLFrontUnescapeCode AguaLFrontSourceUtf8ValidModel AguaLFrontSourceUnescapeState AguaLFrontSourceUnescapeLoop Scan.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontInputSliceRead AguaLFrontUtf8ValidCode
  AguaLFrontUnescapeCode AguaLFrontSourceUtf8ValidModel AguaLFrontSourceUnescapeState AguaLFrontSourceUnescapeLoop.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUnescapeModel.
Definition sourceUnescape m ending index:=decodedValidity[](frontRemaining m ending index).
Local Opaque word byte U W unescapeLoopModel utf8ValidModel.
Theorem unescape_source_model fuel m index ending value :
  U index<=U ending -> U ending<=Z.of_nat(List.length(bytes m 243)) ->
  Z.of_nat(List.length(bytes m 243))<wordModulus -> U ending+4<wordModulus ->
  unescapeModel fuel m asciiClasses index ending=Some value ->
  value=if sourceUnescape m ending index then W 1 else W 0.
Proof.
  intros Order End Length Room Run;destruct fuel as[|fuel];[discriminate|];cbn[unescapeModel]in Run.
  destruct(unescapeLoopModel(Datatypes.S fuel)m asciiClasses index index ending)as[result|]eqn:Loop;[|discriminate].
  pose proof(source_unescape_loop(Datatypes.S fuel)m index index ending result ltac:(lia)End Length Room Loop)as Source.
  assert(Initial:sourceUnescapeState m index index ending=sourceUnescape m ending index).
  { unfold sourceUnescapeState,sourceUnescape;rewrite front_remaining_done;reflexivity. }
  rewrite Initial in Source;destruct result as[|last start].
  - injection Run as Value;subst value;rewrite Source;reflexivity.
  - destruct Source as[Last Source];rewrite Source;eapply utf8_valid_source_model;eassumption.
Qed.
Print Assumptions unescape_source_model.
End AguaLFrontSourceUnescapeModel.
