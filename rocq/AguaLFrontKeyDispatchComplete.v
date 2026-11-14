(** Finite execution of the actual key dispatcher follows checked group
    read bounds and concrete callee lookups, through ordinary L calls. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontKeyDecision AguaLFrontDecisionComplete
 AguaLFrontKeyDecisionBounds AguaLFrontKeyDispatchCode AguaLFrontKeyDispatchExecution.
Import ListNotations X64Words AguaL AguaLFrontKeyDecision AguaLFrontDecisionComplete
 AguaLFrontKeyDecisionBounds AguaLFrontKeyDispatchCode AguaLFrontKeyDispatchExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyDispatchComplete.
Definition groupsBound groups:=Forall(fun g=>keyDecisionBound 0(groupTree g)=true)groups.
Local Opaque word byte U W B UB add eqb.
Theorem group_call_complete p fuel g s:
 lookup p(groupName g)=Some(FunDecl 3 3(decisionCode(groupTree g))) ->
 keyDecisionBound 0(groupTree g)=true ->
 U(locals s 0%nat)+U(locals s 1%nat)<Z.of_nat(List.length(bytes(heap s)243)) ->
 exists t,step p(exec p(Datatypes.S fuel))(groupCall(groupName g))s=
 Ok(Returned[decisionValue(groupTree g)(State(heap s)
   (localsInit[locals s 0%nat;locals s 1%nat;locals s 2%nat]))],t).
Proof.
 intros Lookup Checked Span;unfold groupCall;cbn[step evalArgs evalE bind].
 rewrite(@decision_invoke_complete p fuel(groupName g)(FunDecl 3 3(decisionCode(groupTree g)))
  (groupTree g)[locals s 0%nat;locals s 1%nat;locals s 2%nat]s Lookup eq_refl
  (key_decision_safe(groupTree g)(State(heap s)(localsInit[locals s 0%nat;locals s 1%nat;locals s 2%nat]))Checked Span)).
 cbn[bind step evalArgs evalE setLocs setLoc locals heap Nat.eqb hd tl];eauto.
Qed.
Theorem dispatch_complete p fuel groups s:groupsReady p groups ->groupsBound groups ->
 U(locals s 0%nat)+U(locals s 1%nat)<Z.of_nat(List.length(bytes(heap s)243)) ->
 exists q t,step p(exec p(Datatypes.S fuel))(dispatchCode groups)s=Ok(q,t).
Proof.
 intro Ready;revert s;induction Ready as[|g rest[Lookup Shape]Rest IH];intros s Checked Span.
 - cbn[dispatchCode step evalArgs evalE bind];eauto.
 - unfold groupsBound in Checked;inversion Checked as[|entry entries Head More];subst.
   cbn[dispatchCode step];rewrite member_cond;cbn[bind].
   destruct(memberValue(groupLetters g)(locals s 2%nat)).
   + destruct(group_call_complete p fuel g s Lookup Head Span)as[t Call].
     rewrite Call;cbn[bind];eauto.
   + cbn[step bind];apply IH;assumption.
Qed.
End AguaLFrontKeyDispatchComplete.
Print Assumptions AguaLFrontKeyDispatchComplete.dispatch_complete.
