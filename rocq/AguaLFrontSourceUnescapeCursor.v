(** Exact source meaning of the actual validator's escape cursor. Every
    accepted cursor has a scalar encoding; every rejected escape fails the
    source unescaper, including a final unmatched backslash. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontEscapeModel AguaLFrontPhysicalEscape AguaLFrontPhysicalEscapeModular
  AguaLFrontUnescapeCode AguaLFrontUnescapeCursor AguaLFrontSourceEscapeResult AguaLFrontSourceEscapeExact
  AguaLFrontSourceEscapeStep AguaLFrontSourceEscapeBounds
  Scan ScanEscapeStep ScanFastEscapeOne ScanFastEscapeRange ScanFastEscapeScalarValid ScanUtf8Roundtrip.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontEscapeModel AguaLFrontPhysicalEscape AguaLFrontPhysicalEscapeModular
  AguaLFrontUnescapeCode AguaLFrontUnescapeCursor AguaLFrontSourceEscapeResult AguaLFrontSourceEscapeExact
  AguaLFrontSourceEscapeStep AguaLFrontSourceEscapeBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceUnescapeCursor.
Local Opaque word byte U W add eqb escapeOneModel.
Lemma physical_unescape_bad m ending index rest :
  frontRemaining m ending index=92%nat::rest ->
  escapeOneModel m ending index=[W 0;W 0;W 0] ->
  Scan.unescape(frontRemaining m ending index)=None.
Proof.
  intros Head Decode;rewrite Head;destruct rest as[|d rest];[reflexivity|].
  assert(Suffix:skipn(Datatypes.S(Z.to_nat(U index)))(firstn(Z.to_nat(U ending))(frontInput m))=d::rest).
  { replace(Datatypes.S(Z.to_nat(U index)))with(1+Z.to_nat(U index))%nat by lia.
    rewrite <-skipn_skipn;change(skipn 1(frontRemaining m ending index)=d::rest);rewrite Head;reflexivity. }
  pose proof(physical_escape_source_exact m(Z.to_nat(U ending))(Z.to_nat(U index))d rest
    ltac:(rewrite Z2Nat.id by apply(U_range _);apply(U_range _))Suffix)as Source.
  rewrite !Z2Nat.id in Source by apply(U_range _);rewrite !W_U,Decode in Source.
  cbn[eraseEscapeWords]in Source;rewrite X64Words.eqb_refl in Source.
  rewrite ScanEscapeStep.unescape_slash,<-Source;reflexivity.
Qed.
Theorem source_unescape_cursor m ending index rest :
  U ending<=Z.of_nat(List.length(bytes m 243)) -> U index<U ending ->
  frontRemaining m ending index=92%nat::rest ->
  match unescapeDecodeModel m ending index with
  |None=>Scan.unescape(frontRemaining m ending index)=None
  |Some next=>exists cp,ScanUtf8Roundtrip.Scalar cp /\ U index+2<=U next<=U ending /\
    Scan.unescape(frontRemaining m ending index)=
      option_map(app(Scan.utf8Of cp))(Scan.unescape(frontRemaining m ending next))end.
Proof.
  intros End Before Head.
  assert(Length:List.length(firstn(Z.to_nat(U ending))(frontInput m))=Z.to_nat(U ending)).
  { rewrite firstn_length;unfold frontInput;rewrite map_length;apply Nat.min_l;pose proof(U_range ending);lia. }
  pose proof(physical_escape_no_room m(Z.to_nat(U ending))(Z.to_nat(U index))
    ltac:(rewrite Z2Nat.id by apply(U_range _);apply(U_range _))ltac:(rewrite Length;pose proof(U_range index);lia))as Bridge.
  rewrite !Z2Nat.id in Bridge by apply(U_range _);rewrite !W_U in Bridge.
  rewrite unescape_decode_cursor,Bridge.
  destruct(ScanFastEscapeOne.escape(firstn(Z.to_nat(U ending))(frontInput m))(Z.to_nat(U index)))
    as[[value cursor]|]eqn:Read;cbn[indexedEscapeWords]in Bridge|-*;cbn[escapeCursor].
  - change(eqb(W 1)(W 0))with false.
    pose proof(ScanFastEscapeRange.success _ _ _ _ Read)as Range.
    pose proof(ScanFastEscapeScalarValid.success _ _ _ _ Read)as Scalar.
    destruct(physical_unescape_step m ending index(W 1)(W value)(W(Z.of_nat cursor))rest Head Bridge eq_refl)as[Size Step].
    pose proof(physical_escape_bounds m ending index(W 1)(W value)(W(Z.of_nat cursor))End Before Bridge eq_refl)as Bounds.
    exists(Z.to_nat(U(W value)));split.
    + unfold ScanUtf8Roundtrip.Scalar;rewrite Z2Nat.id by apply(U_range _).
      rewrite word_constant_value by(unfold wordModulus;lia);split;[lia|destruct Scalar;lia].
    + split;assumption.
  - rewrite X64Words.eqb_refl;eapply physical_unescape_bad;eassumption.
Qed.
Print Assumptions source_unescape_cursor.
End AguaLFrontSourceUnescapeCursor.
