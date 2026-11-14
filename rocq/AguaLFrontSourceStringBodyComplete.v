(** The actual scan_string entry guard makes its only initial byte read
    safe; the quoted branch has a constructed finite execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode AguaLFrontUNextCode AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode
 AguaLFrontEscapeLoopCode AguaLFrontHasEscapeCode AguaLFrontStrCloseCode AguaLFrontUnescapeCode
 AguaLFrontScanStringCode AguaLFrontSourceStringQuoteComplete.
Import ListNotations X64Words AguaL AguaLByteCommand AguaLFrontMatchSafe
 AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode AguaLFrontUNextCode AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode
 AguaLFrontEscapeLoopCode AguaLFrontHasEscapeCode AguaLFrontStrCloseCode AguaLFrontUnescapeCode
 AguaLFrontScanStringCode AguaLFrontSourceStringQuoteComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStringBodyComplete.
Local Opaque word byte U W B UB len8 eqb scanStringQuote.
Theorem scan_string_body_exists p fuel closeName hasName unescapeName validName charName byteName valueName hexName threeName nextName s:
 lookup p closeName=Some(exactStrClose stringCloseClasses) ->lookup p hasName=Some(exactHasEscape escapeClasses) ->
 lookup p unescapeName=Some(exactUnescape validName byteName hexName nextName) ->
 lookup p validName=Some(exactUtf8Valid asciiClasses charName) ->lookup p charName=Some exactUtf8Char ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->(2*List.length(bytes(heap s)243)+4<fuel)%nat ->
 exists q t,step p(exec p fuel)(scanStringBody closeName hasName unescapeName validName)s=Ok(q,t).
Proof.
 intros Close Has Escape Valid Char Bytes Hex Four Three Next Size Enough.
 unfold scanStringBody;cbn[step evalC evalE evalCmp bind].
 destruct(U(locals s 0%nat)<?U(len8(heap s)243))eqn:Inside;cbn[bind];[|eauto].
 apply Z.ltb_lt in Inside;pose proof(len8_no_larger(heap s)243);pose proof(U_range(locals s 0%nat)).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(lia))as[value Read].
 unfold ld8,mapResult,checked;rewrite Read;cbn[bind].
 destruct(eqb(W(UB value))(W 34));cbn[bind];[|eauto].
 destruct(scan_string_quote_exists p fuel closeName hasName unescapeName validName charName byteName valueName hexName threeName nextName
  s Close Has Escape Valid Char Bytes Hex Four Three Next ltac:(lia)Size Enough)as[q[t Quote]].
 rewrite Quote;destruct q;cbn[bind step evalArgs evalE];eauto.
all:cbn[step evalArgs evalE bind];eauto.
Qed.
End AguaLFrontSourceStringBodyComplete.
Print Assumptions AguaLFrontSourceStringBodyComplete.scan_string_body_exists.
