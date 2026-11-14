(** Constructed execution of each actual validating-unescape iteration:
    the raw prefix validator and the escape decision are real callees. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLByteCommand
 AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode AguaLFrontHexModel AguaLFrontEscapeLeafComplete
 AguaLFrontUNextCode AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidValue AguaLFrontUtf8ValidInvocation
 AguaLFrontUnescapeCode AguaLFrontUnescapeDecisionComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLByteCommand
 AguaLFrontByteIn AguaLFrontHexValue AguaLFrontHexCode AguaLFrontHexModel AguaLFrontEscapeLeafComplete
 AguaLFrontUNextCode AguaLFrontUtf8CharCode AguaLFrontUtf8ValidCode AguaLFrontUtf8ValidValue AguaLFrontUtf8ValidInvocation
 AguaLFrontUnescapeCode AguaLFrontUnescapeDecisionComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUnescapeIterationComplete.
Local Opaque word byte U W B UB add sub eqb frontByteAt utf8ValidValue unescapeDecision.
Theorem unescape_slash_exists p fuel classes validName charName byteName valueName hexName threeName nextName s:
 lookup p validName=Some(exactUtf8Valid classes charName) ->lookup p charName=Some exactUtf8Char ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 U(locals s 0%nat)<U(locals s 1%nat) ->U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 U(locals s 1%nat)+4<wordModulus ->
 (List.length(bytes(heap s)243)+1<Datatypes.S(Datatypes.S(Datatypes.S fuel)))%nat ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))(unescapeSlash validName byteName hexName nextName)s=Ok(q,t).
Proof.
 intros Valid Char Bytes Hex Four Three Next Inside Bound Room Enough.
 assert(RawBound:U(locals s 0%nat)<=Z.of_nat(List.length(bytes(heap s)243)))by lia.
 assert(RawRoom:U(locals s 0%nat)+4<wordModulus)by lia.
 pose proof(utf8_valid_budget(heap s)(locals s 2%nat)(locals s 0%nat)RawBound)as RawBudget.
 unfold unescapeSlash;cbn[step evalArgs evalE bind].
 rewrite(utf8_valid_complete p(Datatypes.S(Datatypes.S(Datatypes.S fuel)))classes validName charName s
 (locals s 2%nat)(locals s 0%nat)Valid Char RawBound RawRoom ltac:(lia)).
 cbn[bind step evalC evalE evalCmp evalArgs setLocs setLoc locals heap hd tl Nat.eqb].
 destruct(eqb(utf8ValidValue(heap s)classes(locals s 2%nat)(locals s 0%nat))(W 0));
 cbn[step evalArgs evalE evalBin bind setLocs setLoc locals heap hd tl Nat.eqb];[eauto|].
 unfold unescapeAt;cbn[evalE evalBin bind].
 match goal with |-context[invoke p(exec p(Datatypes.S ?f))byteName[?index;?ending]?state]=>
 rewrite(front_byte_complete p f byteName state index ending Bytes ltac:(cbn[setLoc heap];exact Bound))end.
 cbn[bind setLocs setLoc locals heap hd tl Nat.eqb].
 match goal with |-context[step p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))(unescapeDecision hexName nextName)?state]=>
 destruct(unescape_decision_exists p fuel byteName valueName hexName threeName nextName state
  Bytes Hex Four Three Next ltac:(cbn[setLoc heap locals Nat.eqb];exact Bound))as[q[t Decision]];rewrite Decision end.
 destruct q;cbn[bind step evalE];eauto.
Qed.
Theorem unescape_iteration_exists p fuel classes validName charName byteName valueName hexName threeName nextName s:
 lookup p validName=Some(exactUtf8Valid classes charName) ->lookup p charName=Some exactUtf8Char ->
 lookup p byteName=Some exactFrontByteIn ->lookup p valueName=Some exactFrontHexValue ->
 lookup p hexName=Some(exactFrontHex4 byteName valueName) ->lookup p threeName=Some(exactFrontHex3 byteName valueName) ->
 lookup p nextName=Some(exactUNext byteName threeName) ->
 U(locals s 0%nat)<U(locals s 1%nat) ->U(locals s 1%nat)<=Z.of_nat(List.length(bytes(heap s)243)) ->
 U(locals s 1%nat)+4<wordModulus ->
 (List.length(bytes(heap s)243)+1<Datatypes.S(Datatypes.S(Datatypes.S fuel)))%nat ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))(unescapeIteration validName byteName hexName nextName)s=Ok(q,t).
Proof.
 intros Valid Char Bytes Hex Four Three Next Inside Bound Room Enough.
 pose proof(U_range(locals s 0%nat)).
 destruct(@getZ_exists_bound _ (bytes(heap s)243)(U(locals s 0%nat))ltac:(lia))as[value Read].
 unfold unescapeIteration;cbn[step evalE bind];unfold ld8,mapResult,checked;rewrite Read.
 cbn[bind step evalC evalE evalCmp setLoc locals heap Nat.eqb].
 destruct(eqb(W(UB value))(W 92));cbn[negb bind].
 - apply(unescape_slash_exists p fuel classes validName charName byteName valueName hexName threeName nextName);
   cbn[setLoc locals heap Nat.eqb];assumption.
 - unfold unescapeAt;cbn[step evalE evalBin bind];eauto.
Qed.
End AguaLFrontUnescapeIterationComplete.
Print Assumptions AguaLFrontUnescapeIterationComplete.unescape_iteration_exists.
