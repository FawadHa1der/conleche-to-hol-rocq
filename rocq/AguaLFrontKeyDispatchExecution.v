(** Complete actual group dispatch, with ordinary L calls, checked input load,
    early return, finite fuel and caller-local restoration. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontReadOnlyExpr
 AguaLFrontKeyDecision AguaLFrontKeyDispatchCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadOnlyExpr
 AguaLFrontKeyDecision AguaLFrontKeyDispatchCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyDispatchExecution.
Local Opaque word byte W U B UB add eqb.
Lemma member_cond letters s : evalC(memberCond letters)s=Ok(memberValue letters(locals s 2%nat)).
Proof.
 unfold memberValue;induction letters as [|c rest IH];[reflexivity|].
 destruct rest as [|next rest].
 - cbn [memberCond evalC evalE bind evalCmp existsb];now rewrite orb_false_r.
 - cbn [memberCond evalC evalE bind evalCmp existsb] in *.
   destruct(eqb(locals s 2%nat)(W c));cbn [orb];[reflexivity|exact IH].
Qed.
Lemma group_call_success p fuel g s q t :
 lookup p(groupName g)=Some(FunDecl 3 3(decisionCode(groupTree g))) ->
 decisionShape(groupTree g)=true ->
 step p(exec p fuel)(groupCall(groupName g))s=Ok(q,t) ->
 q=Returned [decisionValue(groupTree g)(State(heap s)
   (localsInit[locals s 0%nat;locals s 1%nat;locals s 2%nat]))] /\ heap t=heap s.
Proof.
 intros Lookup Shape Run;unfold groupCall in Run;cbn [step evalArgs evalE bind] in Run.
 destruct(invoke p(exec p fuel)(groupName g)
   [locals s 0%nat;locals s 1%nat;locals s 2%nat]s)as[[vs u]|err]eqn:Call;
   cbn [bind] in Run;try discriminate.
 destruct(@decision_invoke p fuel(groupName g)(FunDecl 3 3(decisionCode(groupTree g)))
   (groupTree g)[locals s 0%nat;locals s 1%nat;locals s 2%nat]s vs u Lookup eq_refl Shape Call)
   as [Values State];subst vs u;cbn [setLocs setLoc locals heap nth hd tl Nat.eqb evalE evalArgs bind] in Run;
   inversion Run;auto.
Qed.
Theorem dispatch_success p fuel groups s q t : groupsReady p groups ->
 step p(exec p fuel)(dispatchCode groups)s=Ok(q,t) ->
 q=Returned[dispatchValue groups(heap s)(locals s 0%nat)(locals s 1%nat)(locals s 2%nat)] /\
 heap t=heap s.
Proof.
 intro Ready;revert s q t;induction Ready as [|g rest [Lookup Shape] Rest IH];intros s q t Run.
 - cbn [dispatchCode dispatchValue step evalArgs evalE bind] in Run;inversion Run;auto.
 - cbn [dispatchCode step] in Run;rewrite member_cond in Run;cbn [bind] in Run.
   cbn [dispatchValue];destruct(memberValue(groupLetters g)(locals s 2%nat))eqn:Member.
   + destruct(step p(exec p fuel)(groupCall(groupName g))s)as[[r u]|err]eqn:Call;
       cbn [bind] in Run;try discriminate.
     destruct(group_call_success p fuel g s r u Lookup Shape Call)as[Return Heap].
     subst r;inversion Run;subst;auto.
   + cbn [step bind] in Run;apply IH;exact Run.
Qed.
Theorem key_at_invoke p fuel name groups s index count values final :
 lookup p name=Some(exactKeyAt groups) -> groupsReady p groups ->
 invoke p(exec p fuel)name[index;count]s=Ok(values,final) ->
 values=[keyAtValue groups(heap s)index count] /\ final=s.
Proof.
 intros Lookup Ready Run;unfold invoke in Run;rewrite Lookup in Run.
 destruct fuel as [|fuel];[discriminate|];cbn [exec] in Run.
 unfold exactKeyAt in Run;cbn [body step evalE evalBin bind locals heap localsInit nth] in Run.
 destruct(ld8(heap s)243(add index(W 1)))as[first|err]eqn:Read;cbn [bind] in Run;try discriminate.
 destruct(step p(exec p fuel)(dispatchCode groups)
   (setLoc(State(heap s)(localsInit[index;count]))2 first))as[[q t]|err]eqn:Dispatch;
   cbn [bind] in Run;try discriminate.
 destruct(dispatch_success p fuel groups _ q t Ready Dispatch)as[Values Heap].
 cbn [setLoc locals heap localsInit nth Nat.eqb] in Values,Heap;subst q.
 unfold ld8,mapResult,checked in Read;destruct(getZ(bytes(heap s)243)(U(add index(W 1))))eqn:Get;
   cbn [bind] in Read;try discriminate.
 inversion Read;subst first;unfold keyAtValue,keyFirst,getD;rewrite Get.
 inversion Run;subst;split;[reflexivity|rewrite Heap;destruct s;reflexivity].
Qed.
Print Assumptions key_at_invoke.
End AguaLFrontKeyDispatchExecution.
