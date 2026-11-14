(** The complete quoted scanner branch selects the exact source escape
    or raw-UTF8 validator. Closing-quote bounds discharge every helper premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice AguaLFrontEscapeLoopCode
  AguaLFrontStrCloseCode AguaLFrontHasEscapeCode AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode AguaLFrontScanStringCode
  AguaLFrontSourceCloseModel AguaLFrontSourceHasEscape AguaLFrontSourceUtf8ValidModel AguaLFrontSourceUnescapeModel
  AguaLFrontSourceScanStringBounds Scan ScanCursorStringEnd ScanCursorEscape.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontInputSlice AguaLFrontEscapeLoopCode
  AguaLFrontStrCloseCode AguaLFrontHasEscapeCode AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode AguaLFrontScanStringCode
  AguaLFrontSourceCloseModel AguaLFrontSourceHasEscape AguaLFrontSourceUtf8ValidModel AguaLFrontSourceUnescapeModel
  AguaLFrontSourceScanStringBounds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceScanStringQuote.
Definition sourceScanQuote m index:=
  let start:=add index(W 1)in
  let ending:=W(Z.of_nat(ScanCursorStringEnd.strClose(frontInput m)(Z.to_nat(U start))))in
  if eqb ending(W 0)then W 0 else
  let accepted:=if ScanCursorEscape.hasEscape(frontInput m)(Z.to_nat(U start))(Z.to_nat(U ending))
    then sourceUnescape m ending start else Scan.validUTF8(frontRemaining m ending start)in
  if accepted then add ending(W 1)else W 0.
Local Opaque word byte U W add eqb strCloseModel utf8ValidModel unescapeModel sourceUnescape Scan.validUTF8.
Lemma string_validation_return (valid:bool) ending value :
  Some(if eqb(if valid then W 1 else W 0)(W 0)then W 0 else add ending(W 1))=Some value ->
  value=if valid then add ending(W 1)else W 0.
Proof.
  destruct valid;[change(eqb(W 1)(W 0))with false|rewrite X64Words.eqb_refl];intro Run;injection Run;auto.
Qed.
Theorem scan_string_quote_source fuel m index value :
  U index<Z.of_nat(List.length(bytes m 243)) -> Z.of_nat(List.length(bytes m 243))+4<wordModulus ->
  scanStringQuoteModel fuel m stringCloseClasses escapeClasses asciiClasses index=Some value ->
  value=sourceScanQuote m index.
Proof.
  intros Before Size Run;unfold scanStringQuoteModel in Run;unfold sourceScanQuote.
  destruct(strCloseModel fuel m stringCloseClasses(add index(W 1)))as[ending|]eqn:Close;[|discriminate].
  pose proof(str_close_source_model fuel m(add index(W 1))ending ltac:(lia)Close)as Closing;rewrite <-Closing.
  destruct(eqb ending(W 0))eqn:Zero;[injection Run;auto|].
  pose proof(string_close_bounds m index ending Before Size Closing Zero)as[Order[End Room]].
  rewrite has_escape_source in Run by lia.
  destruct(ScanCursorEscape.hasEscape(frontInput m)(Z.to_nat(U(add index(W 1))))(Z.to_nat(U ending))).
  - change(eqb(W 1)(W 0))with false in Run.
    destruct(unescapeModel fuel m asciiClasses(add index(W 1))ending)as[result|]eqn:Decode;[|discriminate].
    rewrite(unescape_source_model fuel m(add index(W 1))ending result Order ltac:(lia)ltac:(lia)Room Decode)in Run.
    eapply string_validation_return;exact Run.
  - rewrite X64Words.eqb_refl in Run.
    destruct(utf8ValidModel fuel m asciiClasses(add index(W 1))ending)as[result|]eqn:Decode;[|discriminate].
    rewrite(utf8_valid_source_model fuel m(add index(W 1))ending result ltac:(lia)Room Decode)in Run.
    eapply string_validation_return;exact Run.
Qed.
Print Assumptions scan_string_quote_source.
End AguaLFrontSourceScanStringQuote.
