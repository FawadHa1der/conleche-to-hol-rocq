(** Complete quoted-string execution derives each validator interval
    from the actual closing-quote result and constructs all nested calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
 AguaLFrontUNextCode AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidValue AguaLFrontUtf8ValidInvocation
 AguaLFrontEscapeLoopCode AguaLFrontHasEscapeCode AguaLFrontHasEscapeComplete AguaLFrontStrCloseCode
 AguaLFrontStrCloseValue AguaLFrontStrCloseInvocation AguaLFrontSourceCloseModel AguaLFrontSourceScanStringBounds
 AguaLFrontUnescapeCode AguaLFrontSourceUnescapeModel AguaLFrontSourceUnescapeInvocation AguaLFrontScanStringCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode
 AguaLFrontUNextCode AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidValue AguaLFrontUtf8ValidInvocation
 AguaLFrontEscapeLoopCode AguaLFrontHasEscapeCode AguaLFrontHasEscapeComplete AguaLFrontStrCloseCode
 AguaLFrontStrCloseValue AguaLFrontStrCloseInvocation AguaLFrontSourceCloseModel AguaLFrontSourceScanStringBounds
 AguaLFrontUnescapeCode AguaLFrontSourceUnescapeModel AguaLFrontSourceUnescapeInvocation AguaLFrontScanStringCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStringQuoteComplete.
Local Opaque word byte U W add eqb strCloseValue hasEscapeValue utf8ValidValue sourceUnescape.
Theorem scan_string_quote_exists p fuel closeName hasName unescapeName validName charName byteName valueName hexName threeName nextName s:
 lookup p closeName=Some(exactStrClose stringCloseClasses) ->lookup p hasName=Some(exactHasEscape escapeClasses) ->
 lookup p unescapeName=Some(exactUnescape validName byteName hexName nextName) ->
 lookup p validName=Some(exactUtf8Valid asciiClasses charName) ->lookup p charName=Some exactUtf8Char ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 U(locals s 0%nat)<Z.of_nat(List.length(bytes(heap s)243)) ->
 Z.of_nat(List.length(bytes(heap s)243))+4<wordModulus ->
 (2*List.length(bytes(heap s)243)+4<fuel)%nat ->
 exists q t,step p(exec p fuel)(scanStringQuote closeName hasName unescapeName validName)s=Ok(q,t).
Proof.
 intros Close Has Escape Valid Char Bytes Hex Four Three Next Before Size Enough;destruct fuel as[|fuel];[lia|].
 pose proof(str_close_budget(heap s)(add(locals s 0%nat)(W 1)))as CloseBudget.
 pose proof(str_close_value_model p stringCloseClasses closeName s(add(locals s 0%nat)(W 1))Close)as CloseModel.
 pose proof(str_close_source_model _ (heap s)(add(locals s 0%nat)(W 1))
  (strCloseValue(heap s)stringCloseClasses(add(locals s 0%nat)(W 1)))ltac:(lia)CloseModel)as Closing.
 unfold scanStringQuote,scanStringStart;cbn[step evalE evalArgs evalBin bind].
 rewrite(str_close_complete p(Datatypes.S fuel)stringCloseClasses closeName s(add(locals s 0%nat)(W 1))Close ltac:(lia)).
 cbn[bind step evalC evalE evalCmp evalArgs evalBin setLocs setLoc locals heap hd tl Nat.eqb].
 destruct(eqb(strCloseValue(heap s)stringCloseClasses(add(locals s 0%nat)(W 1)))(W 0))eqn:Zero;
 cbn[step evalArgs evalE evalBin bind setLocs setLoc locals heap hd tl Nat.eqb];[eauto|].
 pose proof(string_close_bounds(heap s)(locals s 0%nat)_ Before Size Closing Zero)as[Order[End Room]].
 match goal with |-context[invoke p(exec p(Datatypes.S fuel))hasName[?index;?ending]?state]=>
 rewrite(has_escape_complete p fuel escapeClasses hasName state index ending Has)end.
 cbn[bind step evalC evalE evalCmp evalArgs evalBin setLocs setLoc locals heap hd tl Nat.eqb].
 destruct(eqb(hasEscapeValue(heap s)escapeClasses(add(locals s 0%nat)(W 1))
  (strCloseValue(heap s)stringCloseClasses(add(locals s 0%nat)(W 1))))(W 0));
 cbn[negb bind step evalArgs evalE].
 - match goal with |-context[invoke p(exec p(Datatypes.S fuel))validName[?index;?ending]?state]=>
   let Budget:=fresh "Budget" in pose proof(utf8_valid_budget(heap state)index ending ltac:(cbn[heap setLoc];lia))as Budget;
   rewrite(utf8_valid_complete p(Datatypes.S fuel)asciiClasses validName charName state index ending Valid Char
    ltac:(cbn[heap setLoc];lia)Room ltac:(cbn[heap setLoc]in Budget;lia))end.
   cbn[bind step evalC evalE evalCmp evalArgs evalBin setLocs setLoc locals heap hd tl Nat.eqb].
   destruct(eqb(utf8ValidValue(heap s)asciiClasses(add(locals s 0%nat)(W 1))
    (strCloseValue(heap s)stringCloseClasses(add(locals s 0%nat)(W 1))))(W 0));
   cbn[bind step evalArgs evalE evalBin setLocs setLoc locals heap hd tl Nat.eqb];eauto.
 - match goal with |-context[invoke p(exec p(Datatypes.S fuel))unescapeName[?index;?ending]?state]=>
   let Budget:=fresh "Budget" in pose proof(utf8_valid_budget(heap state)index ending ltac:(cbn[heap setLoc];lia))as Budget;
   rewrite(unescape_source_complete p(Datatypes.S fuel)unescapeName validName charName byteName valueName hexName threeName nextName
    state index ending Escape Valid Char Bytes Hex Four Three Next Order ltac:(cbn[heap setLoc];lia)
    ltac:(cbn[heap setLoc];lia)Room ltac:(cbn[heap setLoc]in Budget|-*;lia))end.
   cbn[bind step evalC evalE evalCmp evalArgs evalBin setLocs setLoc locals heap hd tl Nat.eqb].
   destruct(sourceUnescape(heap s)(strCloseValue(heap s)stringCloseClasses(add(locals s 0%nat)(W 1)))
    (add(locals s 0%nat)(W 1)));[change(eqb(W 1)(W 0))with false|rewrite X64Words.eqb_refl];
   cbn[bind step evalArgs evalE evalBin setLocs setLoc locals heap hd tl Nat.eqb];eauto.
Qed.
End AguaLFrontSourceStringQuoteComplete.
Print Assumptions AguaLFrontSourceStringQuoteComplete.scan_string_quote_exists.
