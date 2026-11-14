(** The quoted-member branch executes its real three callees. All successful
    helper calls preserve the physical heap and return their proved values. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode
 AguaLFrontKeyEndCode AguaLFrontKeyEndExecution AguaLFrontValueAtCode AguaLFrontValueAtExecution
 AguaLFrontKeyDispatchCode AguaLFrontKeyDispatchExecution AguaLFrontKeyGroups AguaLFrontMemberCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode
 AguaLFrontKeyEndCode AguaLFrontKeyEndExecution AguaLFrontValueAtCode AguaLFrontValueAtExecution
 AguaLFrontKeyDispatchCode AguaLFrontKeyDispatchExecution AguaLFrontKeyGroups AguaLFrontMemberCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemberQuote.
Local Opaque word byte U W B UB add sub eqb.
Lemma member_fail p k s : step p k memberFail s=Ok(Returned memberError,s).
Proof. reflexivity. Qed.
Lemma member_classify_success p fuel classifyName s q t :
 lookup p classifyName=Some frontKeyAt -> groupsReady p frontKeyGroups ->
 step p(exec p fuel)(memberClassify classifyName)s=Ok(q,t) ->
 q=Returned[W 2;locals s 0%nat;locals s 1%nat;
 keyAtValue frontKeyGroups(heap s)(locals s 0%nat)(sub(locals s 3%nat)(add(locals s 0%nat)(W 1)));
 locals s 4%nat] /\ heap t=heap s.
Proof.
 intros Lookup Ready Run;unfold memberClassify in Run;cbn [step evalArgs evalE evalBin bind] in Run.
 destruct(invoke p(exec p fuel)classifyName
 [locals s 0%nat;sub(locals s 3%nat)(add(locals s 0%nat)(W 1))]s)as[[vs u]|err]eqn:Call;
 cbn [bind] in Run;try discriminate.
 destruct(key_at_invoke p fuel classifyName frontKeyGroups s (locals s 0%nat)
 (sub(locals s 3%nat)(add(locals s 0%nat)(W 1)))vs u Lookup Ready Call)as[Values Same].
 subst vs u;cbn [setLocs setLoc locals heap Nat.eqb evalE evalArgs hd tl bind] in Run;inversion Run;auto.
Qed.
Lemma member_value_success p fuel valueName skipName classifyName s q t :
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt -> groupsReady p frontKeyGroups ->
 step p(exec p fuel)(memberValue valueName classifyName)s=Ok(q,t) ->
 q=Returned(let value:=valueAtValue(heap s)(locals s 0%nat)(locals s 3%nat)in
 if eqb value(locals s 0%nat) then memberError else
 [W 2;locals s 0%nat;locals s 1%nat;
 keyAtValue frontKeyGroups(heap s)(locals s 0%nat)(sub(locals s 3%nat)(add(locals s 0%nat)(W 1)));value]) /\ heap t=heap s.
Proof.
 intros Value Skip Classify Ready Run;unfold memberValue in Run.
 cbn [step evalArgs evalE bind] in Run.
 destruct(invoke p(exec p fuel)valueName[locals s 0%nat;locals s 3%nat]s)as[[vs u]|err]eqn:Call;
 cbn [bind] in Run;try discriminate.
 destruct(value_at_invoke p fuel valueName skipName s (locals s 0%nat)(locals s 3%nat)vs u Value Skip Call)
 as[Values Same];subst vs u.
 cbn [setLocs setLoc locals heap Nat.eqb evalE evalC evalCmp evalArgs hd tl bind] in Run.
 cbn zeta;destruct(eqb(valueAtValue(heap s)(locals s 0%nat)(locals s 3%nat))(locals s 0%nat))eqn:Equal;
 cbn [bind] in Run.
 - rewrite member_fail in Run;cbn [bind] in Run;inversion Run;auto.
 - destruct(member_classify_success p fuel classifyName _ q t Classify Ready Run)as[Return Heap].
   cbn [setLoc locals heap Nat.eqb] in Return,Heap;auto.
Qed.
Lemma member_key_success p fuel keyName valueName skipName classifyName s q t :
 lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt -> groupsReady p frontKeyGroups ->
 step p(exec p fuel)(memberKey keyName valueName classifyName)s=Ok(q,t) ->
 q=Returned(let ending:=keyEndValue(heap s)(add(locals s 0%nat)(W 1))in
 if eqb ending(W 0) then memberError else
 let value:=valueAtValue(heap s)(locals s 0%nat)ending in
 if eqb value(locals s 0%nat) then memberError else
 [W 2;locals s 0%nat;locals s 1%nat;
 keyAtValue frontKeyGroups(heap s)(locals s 0%nat)(sub ending(add(locals s 0%nat)(W 1)));value]) /\ heap t=heap s.
Proof.
 intros Key Value Skip Classify Ready Run;unfold memberKey in Run.
 cbn [step evalArgs evalE evalBin bind] in Run.
 destruct(invoke p(exec p fuel)keyName[add(locals s 0%nat)(W 1)]s)as[[vs u]|err]eqn:Call;
 cbn [bind] in Run;try discriminate.
 destruct(key_end_invoke p fuel keyName s(add(locals s 0%nat)(W 1))vs u Key Call)as[Values Same];subst vs u.
 cbn [setLocs setLoc locals heap Nat.eqb evalE evalC evalCmp evalArgs hd tl bind] in Run.
 cbn zeta;destruct(eqb(keyEndValue(heap s)(add(locals s 0%nat)(W 1)))(W 0))eqn:Empty;
 cbn [bind] in Run.
 - rewrite member_fail in Run;cbn [bind] in Run;inversion Run;auto.
 - destruct(member_value_success p fuel valueName skipName classifyName _ q t Value Skip Classify Ready Run)
   as[Return Heap];cbn [setLoc locals heap Nat.eqb] in Return,Heap;auto.
Qed.
Theorem member_quote_success p fuel keyName valueName skipName classifyName s q t :
 lookup p keyName=Some exactKeyEnd ->
 lookup p valueName=Some(exactValueAt skipName) ->lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p classifyName=Some frontKeyAt -> groupsReady p frontKeyGroups ->
 step p(exec p fuel)(memberQuote keyName valueName classifyName)s=Ok(q,t) ->
 q=Returned(memberQuoteValue(heap s)(locals s 0%nat)(locals s 1%nat)) /\ heap t=heap s.
Proof.
 intros Key Value Skip Classify Ready Run;unfold memberQuote in Run.
 cbn [step evalE evalC evalCmp bind] in Run;unfold memberQuoteValue.
 destruct(eqb(locals s 1%nat)(W 0));cbn [bind] in Run.
 - rewrite member_fail in Run;cbn [bind] in Run;inversion Run;auto.
 - exact(member_key_success p fuel keyName valueName skipName classifyName s q t Key Value Skip Classify Ready Run).
Qed.
Print Assumptions member_quote_success.
End AguaLFrontMemberQuote.
