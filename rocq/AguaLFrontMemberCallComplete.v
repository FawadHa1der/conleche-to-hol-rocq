(** Construction of actual value and classification calls inside a member.
    The input bounds are concrete interval facts, preserved by both callees. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode
 AguaLFrontValueAtCode AguaLFrontValueAtComplete AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontKeyFrontComplete AguaLFrontMemberCode AguaLFrontMemberQuote.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode
 AguaLFrontValueAtCode AguaLFrontValueAtComplete AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontKeyFrontComplete AguaLFrontMemberCode AguaLFrontMemberQuote.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemberCallComplete.
Local Opaque word byte U W B UB add sub eqb.
Lemma member_classify_complete p fuel classifyName s:
 lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 U(locals s 0%nat)+1<Z.of_nat(List.length(bytes(heap s)243)) ->
 U(locals s 0%nat)+U(sub(locals s 3%nat)(add(locals s 0%nat)(W 1)))<Z.of_nat(List.length(bytes(heap s)243)) ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S fuel)))(memberClassify classifyName)s=Ok(q,t).
Proof.
 intros Lookup Ready First Span;unfold memberClassify;cbn[step evalArgs evalE evalBin bind].
 rewrite(front_key_at_complete p fuel classifyName s(locals s 0%nat)
  (sub(locals s 3%nat)(add(locals s 0%nat)(W 1)))Lookup Ready First Span).
 cbn[bind step evalArgs evalE setLocs setLoc locals heap Nat.eqb hd tl];eauto.
Qed.
Lemma member_value_complete p fuel valueName skipName classifyName s:
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 U(locals s 0%nat)+1<Z.of_nat(List.length(bytes(heap s)243)) ->
 U(locals s 0%nat)+U(sub(locals s 3%nat)(add(locals s 0%nat)(W 1)))<Z.of_nat(List.length(bytes(heap s)243)) ->
 exists q t,step p(exec p(Datatypes.S(Datatypes.S fuel)))(memberValue valueName classifyName)s=Ok(q,t).
Proof.
 intros Value Skip Classify Ready First Span;unfold memberValue;cbn[step evalArgs evalE bind].
 rewrite(value_at_complete p fuel valueName skipName s(locals s 0%nat)(locals s 3%nat)Value Skip).
 cbn[setLocs setLoc locals heap Nat.eqb evalE evalC evalCmp evalArgs hd tl bind].
 destruct(eqb(valueAtValue(heap s)(locals s 0%nat)(locals s 3%nat))(locals s 0%nat));cbn[bind].
 - rewrite member_fail;cbn[bind];eauto.
 - apply member_classify_complete;assumption.
Qed.
End AguaLFrontMemberCallComplete.
Print Assumptions AguaLFrontMemberCallComplete.member_value_complete.
