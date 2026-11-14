(** The quoted-member branch derives classifier memory safety from the
    actual key_end result, then executes value_at and key_at. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode
 AguaLFrontKeyEndCode AguaLFrontKeyEndComplete AguaLFrontKeyEndBounds AguaLFrontValueAtCode
 AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode AguaLFrontMemberQuote AguaLFrontMemberCallComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode
 AguaLFrontKeyEndCode AguaLFrontKeyEndComplete AguaLFrontKeyEndBounds AguaLFrontValueAtCode
 AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode AguaLFrontMemberQuote AguaLFrontMemberCallComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemberQuoteComplete.
Local Opaque word byte U W B UB add sub eqb.
Lemma member_key_complete p fuel keyName valueName skipName classifyName s:
 lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 U(locals s 0%nat)<U(len8(heap s)243) ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S fuel)))(memberKey keyName valueName classifyName)s=Ok(q,t).
Proof.
 intros Key Value Skip Classify Ready Inside;unfold memberKey;cbn[step evalArgs evalE evalBin bind].
 rewrite(key_end_complete p(Datatypes.S fuel)keyName s(add(locals s 0%nat)(W 1))Key).
 cbn[setLocs setLoc locals heap Nat.eqb evalE evalC evalCmp evalArgs hd tl bind].
 destruct(eqb(keyEndValue(heap s)(add(locals s 0%nat)(W 1)))(W 0))eqn:Empty;cbn[bind].
 - rewrite member_fail;cbn[bind];eauto.
 - apply X64Words.eqb_false in Empty.
   destruct(key_end_classifier_bounds(heap s)(locals s 0%nat)Inside Empty)as[First Span].
   apply member_value_complete with(skipName:=skipName);assumption.
Qed.
Theorem member_quote_complete p fuel keyName valueName skipName classifyName s:
 lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 U(locals s 0%nat)<U(len8(heap s)243) ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S fuel)))(memberQuote keyName valueName classifyName)s=Ok(q,t).
Proof.
 intros Key Value Skip Classify Ready Inside;unfold memberQuote;cbn[step evalE evalC evalCmp bind].
 destruct(eqb(locals s 1%nat)(W 0));cbn[bind].
 - rewrite member_fail;cbn[bind];eauto.
 - apply member_key_complete with(skipName:=skipName);assumption.
Qed.
End AguaLFrontMemberQuoteComplete.
Print Assumptions AguaLFrontMemberQuoteComplete.member_quote_complete.
