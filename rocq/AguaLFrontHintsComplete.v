(** All three hints paths execute at nine evaluation levels: literal
    matching, regular object parsing, and ordinary lexical rejection. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteGuard AguaLFrontQuotedNatCode AguaLFrontQuotedNatComplete
 AguaLFrontSkipCode AguaLFrontSkipComplete AguaLFrontNumEndCode AguaLFrontKeyEndCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontValueAtCode AguaLFrontMatchCode AguaLFrontBinderCode AguaLFrontBinderChoices AguaLFrontBinderTriesComplete
 AguaLFrontHintsNumCode AguaLFrontHintsObjCode AguaLFrontHintsObjComplete AguaLFrontHintsCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteGuard AguaLFrontQuotedNatCode AguaLFrontQuotedNatComplete
 AguaLFrontSkipCode AguaLFrontSkipComplete AguaLFrontNumEndCode AguaLFrontKeyEndCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups
 AguaLFrontValueAtCode AguaLFrontMatchCode AguaLFrontBinderCode AguaLFrontBinderChoices AguaLFrontBinderTriesComplete
 AguaLFrontHintsNumCode AguaLFrontHintsObjCode AguaLFrontHintsObjComplete AguaLFrontHintsCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHintsComplete.
Lemma hints_cases_ready fuel:(7<fuel)%nat ->BinderReady fuel hintsCases.
Proof.
 intro Enough;unfold BinderReady,hintsCases;repeat constructor;
 change(45+7<=59)||change(52+7<=59)||change(7<fuel)%nat;lia.
Qed.
Local Opaque word byte U W add sub eqb hintsObjValue skipValue binderChoice binderTries.
Theorem hints_body_complete p fuel matchName objName keyName classifyName valueName numName numberName digitsName skipName s:
 lookup p matchName=Some(exactMatch wordLiteralBytes) ->lookup p objName=Some(exactHintsObj keyName classifyName valueName numName) ->
 lookup p keyName=Some exactKeyEnd ->lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p numName=Some(exactHintsNum numberName skipName) ->lookup p numberName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->(7<fuel)%nat ->
 exists t,step p(exec p fuel)(hintsBody matchName skipName objName)s=Ok(Returned[hintsValue(heap s)(locals s 0%nat)],t) /\heap t=heap s.
Proof.
 intros Match Obj Key Classify Ready Value Skip Num Number Digits Enough;unfold hintsBody,hintsValue;cbn[step].
 rewrite(quoted_nat_guard(heap s)(locals s 0%nat)s 0 eq_refl eq_refl).
 destruct(quoteAt(heap s)(locals s 0%nat));cbn[bind].
 - destruct(binder_tries_complete p fuel matchName hintsCases s Match(hints_cases_ready fuel Enough))as[q[t Run]].
   destruct(binder_tries p fuel matchName hintsCases s q t Match Run)as[Signal Heap];subst q.
   rewrite Run;cbn[bind];exists t;split;[reflexivity|exact Heap].
 - cbn[step];rewrite byte_guard_complete;destruct(byteGuardValue(heap s)(locals s 0%nat)(W 123));cbn[bind].
   2:{ cbn[hintsNumFail step evalArgs evalE bind];eexists;split;reflexivity. }
   destruct fuel as[|[|[|[|fuel]]]];try lia.
   try unfold hintsObjectBranch;cbn[step evalArgs evalE evalBin bind].
   rewrite(skip_complete p(Datatypes.S(Datatypes.S(Datatypes.S fuel)))whitespaceClasses skipName
    s(add(locals s 0%nat)(W 1))Skip).
   cbn[bind step evalArgs evalE setLocs setLoc locals heap Nat.eqb hd tl].
   match goal with|-context[invoke p(exec p(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))objName[?index]?state]=>
   rewrite(hints_obj_complete p fuel objName keyName classifyName valueName numName numberName digitsName skipName
    state index Obj Key Classify Ready Value Skip Num Number Digits)end.
   cbn[bind step evalArgs evalE setLocs setLoc locals heap Nat.eqb hd tl];eexists;split;reflexivity.
Qed.
End AguaLFrontHintsComplete.
Print Assumptions AguaLFrontHintsComplete.hints_body_complete.
