(** Every reached actual validator iteration either rejects exactly an
    invalid source state or preserves its truth and ordered input cursors. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputSlice AguaLFrontInputByteStep AguaLFrontUtf8CharModel
  AguaLFrontUtf8Advance AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode AguaLFrontSourceUtf8ValidModel
  AguaLFrontSourceUnescapeCursor AguaLFrontSourceUnescapeState Scan.
Import ListNotations X64Words AguaL AguaLFrontInputSlice AguaLFrontInputByteStep AguaLFrontUtf8CharModel
  AguaLFrontUtf8Advance AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode AguaLFrontSourceUtf8ValidModel
  AguaLFrontSourceUnescapeCursor AguaLFrontSourceUnescapeState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUnescapeIteration.
Local Opaque word byte U W add eqb utf8ValidModel unescapeDecodeModel sourceUnescapeState utf8InputByte Scan.validUTF8.
Lemma source_unescape_next_bounds m ending index next :
  U ending<=Z.of_nat(List.length(bytes m 243)) -> U index<U ending ->
  eqb(utf8InputByte m index)(W 92)=true -> unescapeDecodeModel m ending index=Some next ->
  U index+2<=U next<=U ending.
Proof.
  intros End Before Slash Decode;pose proof(front_remaining_head m ending index Before End)as Head.
  apply eqb_spec in Slash;rewrite Slash in Head;change(Z.to_nat(U(W 92)))with 92%nat in Head.
  pose proof(source_unescape_cursor m ending index(frontRemaining m ending(add index(W 1)))End Before Head)as Source.
  rewrite Decode in Source;destruct Source as[cp[Scalar[Bounds Step]]];exact Bounds.
Qed.
Lemma unescape_slash_boolean (valid:bool)(decoded:option word)(source:bool)(after:word->bool)(value:word)(result:unescapeResult) :
  value=(if valid then W 1 else W 0) ->
  source=valid && match decoded with None=>false|Some next=>after next end ->
  Some(if eqb value(W 0)then UnescapeBad else match decoded with
    None=>UnescapeBad|Some next=>UnescapeNext next next end)=Some result ->
  match result with UnescapeBad=>source=false
  |UnescapeNext next run=>decoded=Some next /\ run=next /\ source=after next end.
Proof.
  intros Value Source Run;subst value;destruct valid.
  - change(eqb(W 1)(W 0))with false in Run;cbn[andb]in Source.
    destruct decoded as[next|];injection Run as Result;subst result;auto.
  - rewrite X64Words.eqb_refl in Run;injection Run as Result;subst result;exact Source.
Qed.
Lemma source_unescape_iteration_for fuel m classes index start ending result :
  (forall value,utf8ValidModel fuel m classes start index=Some value ->
    value=if Scan.validUTF8(frontRemaining m index start)then W 1 else W 0) ->
  U start<=U index -> U index<U ending -> U ending<=Z.of_nat(List.length(bytes m 243)) ->
  U ending+4<wordModulus ->
  unescapeIterationModel fuel m classes index start ending=Some result ->
  match result with UnescapeBad=>sourceUnescapeState m start index ending=false
  |UnescapeNext next run=>U run<=U next<=U ending /\
    sourceUnescapeState m start index ending=sourceUnescapeState m run next ending end.
Proof.
  intros Validated Start Before End Room Run;unfold unescapeIterationModel in Run.
  destruct(eqb(utf8InputByte m index)(W 92))eqn:Slash.
  - unfold unescapeSlashModel in Run.
    destruct(utf8ValidModel fuel m classes start index)as[value|]eqn:Validation;[|discriminate].
    pose proof(Validated value eq_refl)as Value.
    pose proof(source_unescape_slash m ending index start End Before Slash)as Source.
    pose proof(unescape_slash_boolean(Scan.validUTF8(frontRemaining m index start))
      (unescapeDecodeModel m ending index)(sourceUnescapeState m start index ending)
      (fun next=>sourceUnescapeState m next next ending)value result Value Source Run)as Result.
    destruct result as[|next run];[exact Result|].
    destruct Result as[Decode[Same Meaning]];subst run;split.
    + pose proof(source_unescape_next_bounds m ending index next End Before Slash Decode);lia.
    + exact Meaning.
  - injection Run as Result;subst result;split.
    + rewrite utf8_advance_unsigned by(pose proof(U_range ending);lia);lia.
    + apply source_unescape_plain;assumption.
Qed.
Theorem source_unescape_iteration fuel m index start ending result :
  U start<=U index -> U index<U ending -> U ending<=Z.of_nat(List.length(bytes m 243)) ->
  U ending+4<wordModulus ->
  unescapeIterationModel fuel m asciiClasses index start ending=Some result ->
  match result with UnescapeBad=>sourceUnescapeState m start index ending=false
  |UnescapeNext next run=>U run<=U next<=U ending /\
    sourceUnescapeState m start index ending=sourceUnescapeState m run next ending end.
Proof.
  intros Start Before End Room Run.
  apply(source_unescape_iteration_for fuel m asciiClasses index start ending result);try assumption.
  intros value Value;apply(utf8_valid_source_model fuel m start index value);try assumption;lia.
Qed.
Print Assumptions source_unescape_iteration.
End AguaLFrontSourceUnescapeIteration.
