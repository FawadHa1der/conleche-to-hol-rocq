(** Trace inversion retains both exception and terminal process outcomes;
    bind and catch cannot manufacture a successful earlier computation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceProcessEffects.
Import ListNotations SourceProcessEffects.
Unset Implicit Arguments.
Module SourceProcessTraceFacts.
Theorem bind_inv A B(p:Program A)(k:A->Program B)trace out:
 Runs(bind p k)trace out->
 (exists value before after,trace=before++after /\ Runs p before(Normal value) /\ Runs(k value)after out) \/
 (exists error,out=Fault error /\ Runs p trace(Fault error)) \/
 (exists code,out=Halted code /\ Runs p trace(Halted code)).
Proof.
 revert trace out;induction p as[value|error|op next IH|code];intros trace out Run;cbn[bind]in Run.
 - left;exists value,[],trace;split;[reflexivity|split;[constructor|exact Run]].
 - inversion Run;subst;right;left;exists error;split;[reflexivity|constructor].
 - inversion Run;subst.
   match goal with H:Runs(bind(next ?reply)k)?rest ?o|-_=>destruct(IH reply rest o H)as[[v[before[after[Equal[First Last]]]]]|[[e[Equal First]]|[n[Equal First]]]]end.
   + left;exists v,((op,reply)::before),after;split;[cbn[app];congruence|split;[constructor;[assumption|exact First]|exact Last]].
   + right;left;exists e;split;[exact Equal|constructor;[assumption|exact First]].
   + right;right;exists n;split;[exact Equal|constructor;[assumption|exact First]].
 - inversion Run;subst;right;right;exists code;split;[reflexivity|constructor].
Qed.
Theorem catch_inv A(p:Program A)(handler:Text->Program A)trace out:
 Runs(catch p handler)trace out->
 (exists value,out=Normal value /\ Runs p trace(Normal value)) \/
 (exists error before after,trace=before++after /\ Runs p before(Fault error) /\ Runs(handler error)after out) \/
 (exists code,out=Halted code /\ Runs p trace(Halted code)).
Proof.
 revert trace out;induction p as[value|error|op next IH|code];intros trace out Run;cbn[catch]in Run.
 - inversion Run;subst;left;exists value;split;[reflexivity|constructor].
 - right;left;exists error,[],trace;split;[reflexivity|split;[constructor|exact Run]].
 - inversion Run;subst.
   match goal with H:Runs(catch(next ?reply)handler)?rest ?o|-_=>destruct(IH reply rest o H)as[[v[Equal First]]|[[e[before[after[Equal[First Last]]]]]|[n[Equal First]]]]end.
   + left;exists v;split;[exact Equal|constructor;[assumption|exact First]].
   + right;left;exists e,((op,reply)::before),after;split;[cbn[app];congruence|split;[constructor;[assumption|exact First]|exact Last]].
   + right;right;exists n;split;[exact Equal|constructor;[assumption|exact First]].
 - inversion Run;subst;right;right;exists code;split;[reflexivity|constructor].
Qed.
Theorem request_inv op trace out:Runs(request op)trace out->
 (trace=[(op,inr tt)] /\ out=Normal tt) \/ (exists error,trace=[(op,inl error)] /\ out=Fault error).
Proof.
 intro Run;inversion Run;subst;destruct reply as[error|[]];cbn in *;
 match goal with H:Runs _ _ _|-_=>inversion H;subst end;[right;exists error|left];split;reflexivity.
Qed.
Theorem request_bind_inv A op(k:unit->Program A)trace out:
 Runs(bind(request op)k)trace out->
 (exists rest,trace=(op,inr tt)::rest /\ Runs(k tt)rest out) \/
 (exists error,trace=[(op,inl error)] /\ out=Fault error).
Proof.
 intro Run;destruct(bind_inv unit A(request op)k trace out Run)as[[v[before[after[Equal[First Last]]]]]|[[e[Equal First]]|[n[Equal First]]]].
 - destruct(request_inv op before(Normal v)First)as[[Prefix Returned]|[e[Prefix Bad]]];[|discriminate].
   inversion Returned;subst v;left;exists after;split;[rewrite Equal,Prefix;reflexivity|exact Last].
 - destruct(request_inv op trace(Fault e)First)as[[Prefix Bad]|[err[Prefix Same]]];[discriminate|].
   right;exists err;split;[exact Prefix|congruence].
 - destruct(request_inv op trace(Halted n)First)as[[Prefix Bad]|[err[Prefix Bad]]];discriminate.
Qed.
Theorem base_request_bind_inv A op(k:unit->Program A)trace out:
 fallible op=false->Runs(bind(request op)k)trace out->
 exists rest,trace=(op,inr tt)::rest /\ Runs(k tt)rest out.
Proof.
 intros Base Run;cbn[request bind]in Run;inversion Run;subst;destruct reply as[error|[]].
 - cbn[GoodReply]in *;congruence.
 - exists trace0;split;[reflexivity|assumption].
Qed.
Fixpoint NoExit{A}(p:Program A):Prop:=match p with
 |Return _|Raise _=>True|Exit _=>False|Call _ next=>forall reply,NoExit(next reply)end.
Theorem no_exit A(p:Program A)trace code:NoExit p->~Runs p trace(Halted code).
Proof.
 intros Good Run;remember(Halted code)as outcome eqn:Equal;revert code Equal Good.
 induction Run;intros result Equal Good;inversion Equal;subst;cbn[NoExit]in Good;[contradiction|eapply IHRun;eauto].
Qed.
Theorem no_exit_bind A B(p:Program A)(k:A->Program B):NoExit p->(forall v,NoExit(k v))->NoExit(bind p k).
Proof. induction p;cbn[NoExit bind];intros Good Next;try tauto;auto. Qed.
Theorem no_exit_catch A(p:Program A)(handler:Text->Program A):NoExit p->(forall e,NoExit(handler e))->NoExit(catch p handler).
Proof. induction p;cbn[NoExit catch];intros Good Next;try tauto;auto. Qed.
Lemma no_exit_request op:NoExit(request op).
Proof. intros[error|[]];exact I. Qed.
End SourceProcessTraceFacts.
Print Assumptions SourceProcessTraceFacts.bind_inv.
Print Assumptions SourceProcessTraceFacts.catch_inv.
Print Assumptions SourceProcessTraceFacts.request_bind_inv.
