(** Complete execution of the actual regular-hints object reader. A
    successful key terminator establishes every key classifier read bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontQuotedNatCode AguaLFrontQuotedNatComplete AguaLFrontKeyEndCode AguaLFrontKeyEndComplete AguaLFrontKeyEndBounds
 AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontKeyFrontComplete AguaLFrontValueAtCode AguaLFrontValueAtComplete
 AguaLFrontHintsNumCode AguaLFrontHintsNumComplete AguaLFrontHintsObjCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontQuotedNatCode AguaLFrontQuotedNatComplete AguaLFrontKeyEndCode AguaLFrontKeyEndComplete AguaLFrontKeyEndBounds
 AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontKeyFrontComplete AguaLFrontValueAtCode AguaLFrontValueAtComplete
 AguaLFrontHintsNumCode AguaLFrontHintsNumComplete AguaLFrontHintsObjCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHintsObjComplete.
Local Opaque word byte U W add sub eqb keyEndValue keyAtValue valueAtValue hintsNumValue.
Theorem hints_obj_body_complete p fuel keyName classifyName valueName numName numberName digitsName skipName s:
 lookup p keyName=Some exactKeyEnd ->lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p numName=Some(exactHintsNum numberName skipName) ->lookup p numberName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 exists t,step p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))(hintsObjBody keyName classifyName valueName numName)s=
 Ok(Returned[hintsObjValue(heap s)(locals s 0%nat)],t) /\heap t=heap s.
Proof.
 intros Key Classify Ready Value Skip Num Number Digits;unfold hintsObjBody,hintsObjValue;cbn[step evalC].
 rewrite(quoted_nat_guard(heap s)(locals s 0%nat)s 0 eq_refl eq_refl).
 destruct(quoteAt(heap s)(locals s 0%nat))eqn:Quote;cbn[bind negb step hintsNumFail evalArgs evalE];
 [|eexists;split;reflexivity].
 assert(Inside:U(locals s 0%nat)<U(len8(heap s)243)).
 { unfold quoteAt in Quote;apply andb_true_iff in Quote as[Inside _];apply Z.ltb_lt;exact Inside. }
 try unfold hintsObjRest;cbn[step evalArgs evalE evalBin bind].
 rewrite(key_end_complete p(Datatypes.S(Datatypes.S fuel))keyName s(add(locals s 0%nat)(W 1))Key).
 cbn[bind step evalC evalE evalCmp evalArgs evalBin setLocs setLoc locals heap Nat.eqb hd tl].
 destruct(eqb(keyEndValue(heap s)(add(locals s 0%nat)(W 1)))(W 0))eqn:Empty;
 cbn[bind step hintsNumFail evalArgs evalE evalBin setLoc locals heap Nat.eqb];[eexists;split;reflexivity|].
 apply X64Words.eqb_false in Empty;destruct(key_end_classifier_bounds(heap s)(locals s 0%nat)Inside Empty)as[First Span].
 rewrite(front_key_at_complete p(Datatypes.S fuel)classifyName
 (setLoc s 1(keyEndValue(heap s)(add(locals s 0%nat)(W 1))))(locals s 0%nat)
 (sub(keyEndValue(heap s)(add(locals s 0%nat)(W 1)))(add(locals s 0%nat)(W 1)))Classify Ready First Span).
 cbn[bind step evalC evalE evalCmp evalArgs evalBin setLocs setLoc locals heap Nat.eqb hd tl].
 destruct(eqb(keyAtValue frontKeyGroups(heap s)(locals s 0%nat)
 (sub(keyEndValue(heap s)(add(locals s 0%nat)(W 1)))(add(locals s 0%nat)(W 1))))(W 51));
 cbn[negb bind step hintsNumFail evalArgs evalE];[|eexists;split;reflexivity].
 match goal with|-context[invoke p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))valueName[?index;?ending]?state]=>
 rewrite(value_at_complete p(Datatypes.S fuel)valueName skipName state index ending Value Skip)end.
 cbn[bind step evalC evalE evalCmp evalArgs evalBin setLocs setLoc locals heap Nat.eqb hd tl].
 destruct(eqb(valueAtValue(heap s)(locals s 0%nat)(keyEndValue(heap s)(add(locals s 0%nat)(W 1))))(locals s 0%nat));
 cbn[bind step hintsNumFail evalArgs evalE];[eexists;split;reflexivity|].
 match goal with|-context[invoke p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))numName[?index]?state]=>
 rewrite(hints_num_complete p fuel numName numberName digitsName skipName state index Num Number Digits Skip)end.
 cbn[bind step evalArgs evalE setLocs setLoc locals heap Nat.eqb hd tl];eexists;split;reflexivity.
Qed.
Theorem hints_obj_complete p fuel name keyName classifyName valueName numName numberName digitsName skipName s index:
 lookup p name=Some(exactHintsObj keyName classifyName valueName numName) ->
 lookup p keyName=Some exactKeyEnd ->lookup p classifyName=Some frontKeyAt ->groupsReady p frontKeyGroups ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p numName=Some(exactHintsNum numberName skipName) ->lookup p numberName=Some(exactNumEnd digitsName) ->
 lookup p digitsName=Some(exactSkip decimalClasses) ->
 invoke p(exec p(Datatypes.S(Datatypes.S(Datatypes.S(Datatypes.S fuel)))))name[index]s=Ok([hintsObjValue(heap s)index],s).
Proof.
 intros Name Key Classify Ready Value Skip Num Number Digits.
 destruct(hints_obj_body_complete p fuel keyName classifyName valueName numName numberName digitsName skipName
 (State(heap s)(localsInit[index]))Key Classify Ready Value Skip Num Number Digits)as[t[Run Heap]].
 unfold invoke;rewrite Name.
 change(bind(step p(exec p(Datatypes.S(Datatypes.S(Datatypes.S fuel))))
 (hintsObjBody keyName classifyName valueName numName)(State(heap s)(localsInit[index])))
 (fun result=>let '(signal,last):=result in Ok(retVal signal,State(heap last)(locals s)))=Ok([hintsObjValue(heap s)index],s)).
 rewrite Run;cbn[bind retVal];rewrite Heap;destruct s;reflexivity.
Qed.
End AguaLFrontHintsObjComplete.
Print Assumptions AguaLFrontHintsObjComplete.hints_obj_complete.
