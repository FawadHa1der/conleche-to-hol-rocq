(** The source invariant retains the unvalidated raw prefix explicitly.
    Scalar UTF8 boundaries justify validating separate raw runs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontInputSliceRead AguaLFrontInputByteStep
  AguaLFrontUtf8CharModel AguaLFrontUnescapeCode AguaLFrontSourceUnescapeCursor
  Scan ScanEscapeStep ScanUtf8Segments.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontInputSliceRead AguaLFrontInputByteStep
  AguaLFrontUtf8CharModel AguaLFrontUnescapeCode AguaLFrontSourceUnescapeCursor.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUnescapeState.
Definition decodedValidity prefix input:=match Scan.unescape input with
  |None=>false|Some output=>Scan.validUTF8(prefix++output)end.
Definition sourceUnescapeState m start index ending:=
  decodedValidity(frontRemaining m index start)(frontRemaining m ending index).
Local Opaque word byte U W B UB add eqb.
Lemma source_unescape_plain m ending index start :
  U start<=U index -> U index<U ending -> U ending<=Z.of_nat(List.length(bytes m 243)) ->
  eqb(utf8InputByte m index)(W 92)=false ->
  sourceUnescapeState m start index ending=sourceUnescapeState m start(add index(W 1))ending.
Proof.
  intros Start Before End Plain.
  assert(Char:Z.to_nat(U(utf8InputByte m index))<>92%nat).
  { intro Equal;apply eqb_false in Plain;apply Plain;apply U_injective.
    change(U(W 92))with 92;pose proof(U_range(utf8InputByte m index));lia. }
  unfold sourceUnescapeState;rewrite(front_prefix_byte m ending index start Start Before End).
  rewrite(front_remaining_head m ending index Before End)at 1.
  unfold decodedValidity;rewrite ScanEscapeStep.unescape_raw by exact Char.
  destruct(Scan.unescape(frontRemaining m ending(add index(W 1))))as[output|];[|reflexivity].
  cbn[option_map];rewrite <-app_assoc;reflexivity.
Qed.
Lemma source_unescape_slash m ending index start :
  U ending<=Z.of_nat(List.length(bytes m 243)) -> U index<U ending ->
  eqb(utf8InputByte m index)(W 92)=true ->
  sourceUnescapeState m start index ending=
    Scan.validUTF8(frontRemaining m index start)&&
    match unescapeDecodeModel m ending index with
    |None=>false|Some next=>sourceUnescapeState m next next ending end.
Proof.
  intros End Before Slash.
  pose proof(front_remaining_head m ending index Before End)as Head.
  apply eqb_spec in Slash;rewrite Slash in Head;change(Z.to_nat(U(W 92)))with 92%nat in Head.
  pose proof(source_unescape_cursor m ending index(frontRemaining m ending(add index(W 1)))End Before Head)as Source.
  unfold sourceUnescapeState;destruct(unescapeDecodeModel m ending index)as[next|]eqn:Decode.
  - destruct Source as[cp[Scalar[Bounds Step]]];rewrite front_remaining_done.
    unfold decodedValidity;rewrite Step;destruct(Scan.unescape(frontRemaining m ending next))as[output|].
    + cbn[option_map app];apply ScanUtf8Segments.valid_split;exact Scalar.
    + cbn;rewrite andb_false_r;reflexivity.
  - unfold decodedValidity;rewrite Source,andb_false_r;reflexivity.
Qed.
Lemma source_unescape_end m start ending :
  sourceUnescapeState m start ending ending=Scan.validUTF8(frontRemaining m ending start).
Proof. unfold sourceUnescapeState;rewrite front_remaining_done;cbn[decodedValidity Scan.unescape];rewrite app_nil_r;reflexivity. Qed.
Print Assumptions source_unescape_slash.
End AguaLFrontSourceUnescapeState.
