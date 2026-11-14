(** Finite binder literal alternatives invoke the proved terminating matcher.
    Per-alternative ROM and fuel bounds are arithmetic, not call certificates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontMatchCode
 AguaLFrontMatchTotal AguaLFrontMatchInvocation AguaLFrontBinderCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontMatchCode
 AguaLFrontMatchTotal AguaLFrontMatchInvocation AguaLFrontBinderCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBinderTriesComplete.
Definition BinderReady fuel (cases:list(Z*Z*Z)):=Forall(fun '(offset,count,delta)=>
 U(W offset)+U(W count)<=Z.of_nat(List.length wordLiteralBytes) /\
 (Z.to_nat(U(W count))<fuel)%nat)cases.
Local Opaque word byte U W B UB add eqb matchValue.
Theorem binder_tries_complete p fuel name cases s:
 lookup p name=Some(exactMatch wordLiteralBytes) ->BinderReady fuel cases ->
 exists q t,step p(exec p fuel)(binderTries name cases)s=Ok(q,t).
Proof.
 intros Lookup;revert s;induction cases as[|[[offset count]delta]rest IH];intros s Ready.
 - cbn[binderTries step evalArgs evalE bind];eauto.
 - unfold BinderReady in Ready;inversion Ready as[|entry entries Head More];subst.
   cbn in Head;destruct Head as[Size Enough].
   cbn[binderTries step evalArgs evalE evalBin bind].
   rewrite(match_complete p fuel name wordLiteralBytes s(add(locals s 0%nat)(W 1))(W offset)(W count)Lookup Size Enough).
   cbn[step evalC evalCmp evalArgs evalE evalBin bind setLocs setLoc locals heap hd tl Nat.eqb].
   destruct(negb(eqb(matchValue(heap s)wordLiteralBytes(add(locals s 0%nat)(W 1))(W offset)(W count)(W 0))(W 0)));
   cbn[step evalArgs evalE evalBin bind];[eauto|].
   apply IH;exact More.
Qed.
Lemma binder_cases_ready fuel:(15<fuel)%nat ->BinderReady fuel binderCases.
Proof.
 intro Enough;unfold BinderReady,binderCases;repeat constructor;
 change(0+8<=59) || change(8+9<=59) || change(17+15<=59) || change(32+13<=59) ||
 change(8<fuel)%nat || change(9<fuel)%nat || change(15<fuel)%nat || change(13<fuel)%nat;lia.
Qed.
End AguaLFrontBinderTriesComplete.
Print Assumptions AguaLFrontBinderTriesComplete.binder_tries_complete.
