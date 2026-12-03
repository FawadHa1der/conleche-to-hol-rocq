(** Source-only draft: actual recursive execution preserves the two EREC
    projections when every selected body passes the static footprint check.
    The final checker binding must discharge Closed by computation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLStage.
From ConLeche Require Import AguaLBceState.
From ConLeche Require Import AguaLHeapReadOnly.
From ConLeche Require Import AguaLErecPreserved.
From ConLeche Require Import AguaLErecProtection.
Import ListNotations X64Words AguaL AguaLStage AguaLBceState AguaLHeapReadOnly
 AguaLErecPreserved AguaLErecProtection.
Unset Implicit Arguments.
Module AguaLErecProtectionCalls.
Theorem protected_step calls p k:Closed calls p->
 (forall c s r final,protects calls c=true->k c s=Ok(r,final)->ErecPreserved(heap s)(heap final))->
 forall c s r final,protects calls c=true->step p k c s=Ok(r,final)->ErecPreserved(heap s)(heap final).
Proof.
 intros Closed K c;induction c as[|x expression|a index expression|a index expression|
  first IHfirst second IHsecond|condition first IHfirst second IHsecond|condition body IHbody|
  |expressions|xs name arguments|expression|global expression|a tier index expression|
  destination index source start count|destination index source start count|
  x source start stop classes|a tier index expression];
  intros initial r final Safe Run;cbn[protects]in Safe;try discriminate;cbn[step]in Run.
 - injection Run as Signal State;subst;apply AguaLErecPreserved.refl.
 - read_eval Run;injection Run as Signal State;subst;apply AguaLErecPreserved.refl.
 - read_eval Run;match type of Run with context[bound ?i(bytes(heap initial)?a)]=>destruct(bound i(bytes(heap initial)a))end;[|discriminate].
   injection Run as Signal State;subst;apply AguaLErecPreserved.byte.
 - destruct(evalE index initial)as[address|error]eqn:Index;cbn[bind]in Run;[|discriminate].
   destruct(evalE expression initial)as[value|error]eqn:Value;cbn[bind]in Run;[|discriminate].
   destruct(bound address(words(heap initial)(tier0 a)))eqn:Bound;[|discriminate].
   injection Run as Signal State;subst;destruct(plain_allowed a index initial address Safe Index)as[Array Cell].
   apply AguaLErecPreserved.word;assumption.
 - apply andb_true_iff in Safe as[A B].
   destruct(step p k first initial)as[[signal middle]|error]eqn:First;cbn[bind]in Run;[|discriminate].
   pose proof(IHfirst initial signal middle A First)as Frame;destruct signal.
   + eapply AguaLErecPreserved.trans;[exact Frame|eapply IHsecond;[exact B|exact Run]].
   + injection Run as Signal State;subst;exact Frame.
   + injection Run as Signal State;subst;exact Frame.
 - apply andb_true_iff in Safe as[A B];read_eval Run;destruct b;[eapply IHfirst|eapply IHsecond];eassumption.
 - read_eval Run;destruct b.
   + destruct(step p k body initial)as[[signal middle]|error]eqn:First;cbn[bind]in Run;[|discriminate].
     pose proof(IHbody initial signal middle Safe First)as Frame;destruct signal.
     * eapply AguaLErecPreserved.trans;[exact Frame|exact(K(While condition body)middle r final Safe Run)].
     * injection Run as Signal State;subst;exact Frame.
     * injection Run as Signal State;subst;exact Frame.
   + injection Run as Signal State;subst;apply AguaLErecPreserved.refl.
 - injection Run as Signal State;subst;apply AguaLErecPreserved.refl.
 - read_eval Run;injection Run as Signal State;subst;apply AguaLErecPreserved.refl.
 - read_eval Run;unfold invoke in Run.
   destruct(lookup p name)as[fd|]eqn:Lookup;cbn[bind]in Run;[|discriminate].
   destruct(k(body fd)(State(heap initial)(localsInit l)))as[[signal middle]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
   injection Run as Signal State;subst;rewrite setLocs_heap.
   exact(K(body fd)(State(heap initial)(localsInit l))signal middle(Closed name fd Safe Lookup)Body).
 - read_eval Run;discriminate.
 - read_eval Run;injection Run as Signal State;subst;apply AguaLErecPreserved.global.
 - read_eval Run;match type of Run with context[bound ?i(words(heap initial)?a)]=>destruct(bound i(words(heap initial)a))end;[|discriminate].
   injection Run as Signal State;subst;destruct(tier_allowed a w Safe)as[Array Control].
   apply AguaLErecPreserved.word;[exact Array|left;exact Control].
 - read_eval Run.
   destruct((U w<=?U w0)%Z&&(U w0<=?Z.of_nat(List.length(src8(heap initial)source)))%Z);[|discriminate].
   injection Run as Signal State;subst;apply AguaLErecPreserved.refl.
 - read_eval Run;match type of Run with context[(U ?index/2<?Z.of_nat(List.length(words(heap initial)?array)))%Z]=>
    destruct((U index/2<?Z.of_nat(List.length(words(heap initial)array)))%Z)end;[|discriminate].
   injection Run as Signal State;subst;destruct(tier_allowed a w Safe)as[Array Control].
   apply AguaLErecPreserved.half;assumption.
Qed.
Theorem protected_exec calls p:Closed calls p->forall fuel c s r final,
 protects calls c=true->exec p fuel c s=Ok(r,final)->ErecPreserved(heap s)(heap final).
Proof.
 intros Closed fuel;induction fuel as[|fuel IH];intros c s r final Safe Run;[discriminate|].
 eapply protected_step;[exact Closed|exact IH|exact Safe|exact Run].
Qed.
Theorem protected_call calls p fuel name arguments s values final:
 Closed calls p->calls name=true->invoke p(exec p fuel)name arguments s=Ok(values,final)->
 ErecPreserved(heap s)(heap final).
Proof.
 intros Closed Allowed Run;unfold invoke in Run;destruct(lookup p name)as[fd|]eqn:Lookup;cbn[bind]in Run;[|discriminate].
 destruct(exec p fuel(body fd)(State(heap s)(localsInit arguments)))as[[signal middle]|error]eqn:Body;cbn[bind]in Run;[|discriminate].
 injection Run as Values Final;subst final.
 exact(protected_exec calls p Closed fuel(body fd)(State(heap s)(localsInit arguments))signal middle(Closed name fd Allowed Lookup)Body).
Qed.
End AguaLErecProtectionCalls.
Print Assumptions AguaLErecProtectionCalls.protected_call.
