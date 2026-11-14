(** Complete actual finite scan_string model equals the audited source
    scanner's success cursor or zero on any source error. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice AguaLFrontUtf8CharModel
  AguaLFrontStrCloseCode AguaLFrontEscapeLoopCode AguaLFrontUtf8ValidCode AguaLFrontScanStringCode
  AguaLFrontSourceScanStringQuote AguaLFrontSourceScanStringReadout ScanCursor ScanFastString.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontHasEscapeSlice AguaLFrontUtf8CharModel
  AguaLFrontStrCloseCode AguaLFrontEscapeLoopCode AguaLFrontUtf8ValidCode AguaLFrontScanStringCode
  AguaLFrontSourceScanStringQuote AguaLFrontSourceScanStringReadout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceScanStringModel.
Local Opaque word byte U W add eqb len8 scanStringQuoteModel.
Theorem scan_string_source_model fuel m index value :
  Z.of_nat(List.length(bytes m 243))+4<wordModulus ->
  scanStringModel fuel m stringCloseClasses escapeClasses asciiClasses index=Some value ->
  value=sourceScanString m index.
Proof.
  intros Size Run;destruct fuel as[|fuel];[discriminate|];cbn[scanStringModel scanStringBodyModel]in Run.
  unfold scanStringBodyModel in Run.
  assert(Length:U(len8 m 243)=Z.of_nat(List.length(bytes m 243))).
  { apply input_length_word;lia. }
  rewrite Length in Run;destruct(U index<?Z.of_nat(List.length(bytes m 243)))eqn:Before;cbn[andb]in Run.
  - apply Z.ltb_lt in Before;destruct(eqb(utf8InputByte m index)(W 34))eqn:Quote.
    + rewrite(scan_string_quote_source fuel m index value Before Size Run);
        apply source_scan_quote_readout;assumption.
    + injection Run as Value;subst value;rewrite string_input_quote in Quote.
      unfold sourceScanString,ScanFastString.scanString;rewrite Quote;reflexivity.
  - apply Z.ltb_ge in Before;injection Run as Value;subst value.
    assert(End:ScanCursor.byteAt(frontInput m)(Z.to_nat(U index))=0%nat).
    { unfold ScanCursor.byteAt;apply nth_overflow;unfold frontInput;rewrite map_length;pose proof(U_range index);lia. }
    unfold sourceScanString,ScanFastString.scanString;rewrite End;reflexivity.
Qed.
Print Assumptions scan_string_source_model.
End AguaLFrontSourceScanStringModel.
