(** The physical quoted-branch source model is the actual source string
    scanner's acceptance/cursor result, including all malformed strings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontUtf8CharModel AguaLFrontUtf8CharInput AguaLFrontSourceSimpleEscape
  AguaLFrontSourceUnescapeState AguaLFrontSourceUnescapeModel AguaLFrontSourceScanStringBounds AguaLFrontSourceScanStringQuote
  Scan ScanCursor ScanCursorResult ScanCursorStringEnd ScanCursorEscape ScanFastString ScanFastUnescape.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontInputSlice
  AguaLFrontUtf8CharModel AguaLFrontUtf8CharInput AguaLFrontSourceSimpleEscape
  AguaLFrontSourceUnescapeState AguaLFrontSourceUnescapeModel AguaLFrontSourceScanStringBounds AguaLFrontSourceScanStringQuote.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceScanStringReadout.
Definition stringReadout(result:ScanCursorResult.Result(list nat)):=match result with
  |ScanCursorResult.Success _ next=>W(Z.of_nat next)|ScanCursorResult.Failure _ _=>W 0 end.
Definition sourceScanString m index:=stringReadout(ScanFastString.scanString(frontInput m)(Z.to_nat(U index))).
Local Opaque word byte U W B UB add.
Lemma string_input_byte m index : U(utf8InputByte m index)=Z.of_nat(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index))).
Proof.
  unfold ScanCursor.byteAt;rewrite front_input_nth,Z2Nat.id by apply(U_range _);apply utf8_input_byte_value.
Qed.
Lemma string_input_quote m index : eqb(utf8InputByte m index)(W 34)=
  Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U index)))34.
Proof. unfold eqb;rewrite string_input_byte;change(U(W 34))with 34;symmetry;apply nat_eq_z. Qed.
Theorem source_scan_quote_readout m index :
  U index<Z.of_nat(List.length(bytes m 243)) -> Z.of_nat(List.length(bytes m 243))+4<wordModulus ->
  eqb(utf8InputByte m index)(W 34)=true -> sourceScanQuote m index=sourceScanString m index.
Proof.
  intros Before Size Quote;rewrite string_input_quote in Quote.
  assert(Start:Z.to_nat(U(add index(W 1)))=(Z.to_nat(U index)+1)%nat).
  { rewrite(string_start_unsigned m index Before ltac:(lia));pose proof(U_range index);lia. }
  unfold sourceScanString,ScanFastString.scanString;rewrite Quote;cbn[negb].
  unfold sourceScanQuote;rewrite Start.
  remember(ScanCursorStringEnd.strClose(frontInput m)(Z.to_nat(U index)+1))as ending eqn:Closing;cbn zeta.
  destruct(Nat.eqb ending 0)eqn:Zero.
  - apply Nat.eqb_eq in Zero;rewrite Zero;reflexivity.
  - apply Nat.eqb_neq in Zero.
    assert(Bounds:((Z.to_nat(U index)+1)<=ending< List.length(frontInput m))%nat).
    { rewrite Closing;apply ScanCursorStringEnd.strClose_bounds;rewrite <-Closing;exact Zero. }
    assert(InputLength:List.length(frontInput m)=List.length(bytes m 243))by(unfold frontInput;apply map_length).
    assert(EndU:U(W(Z.of_nat ending))=Z.of_nat ending)by(apply word_constant_value;rewrite InputLength in Bounds;lia).
    assert(Nonzero:eqb(W(Z.of_nat ending))(W 0)=false).
    { apply eqb_false;intro Equal;pose proof(f_equal U Equal)as Same;rewrite EndU in Same;change(U(W 0))with 0 in Same;lia. }
    rewrite Nonzero,EndU,Nat2Z.id.
    assert(Next:add(W(Z.of_nat ending))(W 1)=W(Z.of_nat(ending+1))).
    { apply U_injective;rewrite add_unsigned,EndU;change(U(W 1))with 1.
      rewrite word_constant_value by(rewrite InputLength in Bounds;lia).
      rewrite Z.mod_small by(rewrite InputLength in Bounds;lia);lia. }
    rewrite Next.
    assert(Body:frontRemaining m(W(Z.of_nat ending))(add index(W 1))=
      firstn(ending-(Z.to_nat(U index)+1))(skipn(Z.to_nat(U index)+1)(frontInput m))).
    { rewrite string_body_slice,EndU,Nat2Z.id,Start;reflexivity. }
    destruct(ScanCursorEscape.hasEscape(frontInput m)(Z.to_nat(U index)+1)ending).
    + rewrite ScanFastUnescape.source;unfold sourceUnescape,decodedValidity;rewrite Body.
      destruct(Scan.unescape(firstn(ending-(Z.to_nat(U index)+1))(skipn(Z.to_nat(U index)+1)(frontInput m))))as[output|];[|reflexivity].
      cbn[app];unfold ScanFastUnescape.finish;destruct(Scan.validUTF8 output);reflexivity.
    + rewrite Body;unfold ScanFastUnescape.finish;
      destruct(Scan.validUTF8(firstn(ending-(Z.to_nat(U index)+1))(skipn(Z.to_nat(U index)+1)(frontInput m))));reflexivity.
Qed.
Print Assumptions source_scan_quote_readout.
End AguaLFrontSourceScanStringReadout.
