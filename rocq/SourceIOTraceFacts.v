(** Inversion for finite observations of typed, potentially unbounded source
    IO.  Successful continuations cannot erase a prior failure or exit. *)
From Stdlib Require Import Lists.List Logic.Eqdep_dec.
From ConLeche Require Import SourceProcessEffects SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceIOTraceFacts.
Lemma catch_unfold A(p:Program A)(handler:Text->Program A):catch p handler=match p with
 |Return value=>Return value|Raise error=>handler error|Panic message=>Panic message|Exit code=>Exit code
 |Call op continuation=>Call op(fun reply=>catch(continuation reply)handler)end.
Proof.
 rewrite <-(observe_eq _ (catch p handler));destruct p;try reflexivity.
 change(observe(handler error)=handler error);apply observe_eq.
Qed.
Theorem bind_inv A B(p:Program A)(next:A->Program B)trace out:
 Runs(bind p next)trace out->
 (exists value before after,trace=before++after /\ Runs p before(Normal value) /\ Runs(next value)after out) \/
 (exists error,out=Fault error /\ Runs p trace(Fault error)) \/
 (exists code,out=Halted code /\ Runs p trace(Halted code)).
Proof.
 revert p;induction trace as[|event trace IH];intro p;destruct p as[value|error|message|k op continuation|code];
 rewrite bind_unfold;intro Run.
 all:try solve[left;exists value,[],[];repeat split;[constructor|exact Run]].
 all:try solve[left;exists value,[],(event::trace);repeat split;[constructor|exact Run]].
 all:try solve[inversion Run;subst;right;left;exists error;split;[reflexivity|constructor]].
 all:try solve[inversion Run;subst;right;right;exists code;split;[reflexivity|constructor]].
 all:try solve[inversion Run].
 all:destruct(call_inv _ _ _ _ _ _ Run)as[reply[rest[Events[Good Next]]]];try discriminate.
 inversion Events;subst event rest.
 destruct(IH(continuation reply)Next)as[[value[before[after[Equal[First Last]]]]]|[[error[Equal First]]|[code[Equal First]]]].
 - left;exists value,(Response op reply::before),after;split;[cbn[app];congruence|].
   split;[constructor;assumption|exact Last].
 - right;left;exists error;split;[exact Equal|constructor;assumption].
 - right;right;exists code;split;[exact Equal|constructor;assumption].
Qed.
Theorem catch_inv A(p:Program A)(handler:Text->Program A)trace out:
 Runs(catch p handler)trace out->
 (exists value,out=Normal value /\ Runs p trace(Normal value)) \/
 (exists error before after,trace=before++after /\ Runs p before(Fault error) /\ Runs(handler error)after out) \/
 (exists code,out=Halted code /\ Runs p trace(Halted code)).
Proof.
 revert p;induction trace as[|event trace IH];intro p;destruct p as[value|error|message|k op continuation|code];
 rewrite catch_unfold;intro Run.
 all:try solve[inversion Run;subst;left;exists value;split;[reflexivity|constructor]].
 all:try solve[right;left;exists error,[],[];repeat split;[constructor|exact Run]].
 all:try solve[right;left;exists error,[],(event::trace);repeat split;[constructor|exact Run]].
 all:try solve[inversion Run;subst;right;right;exists code;split;[reflexivity|constructor]].
 all:try solve[inversion Run].
 all:destruct(call_inv _ _ _ _ _ _ Run)as[reply[rest[Events[Good Next]]]];try discriminate.
 inversion Events;subst event rest.
 destruct(IH(continuation reply)Next)as[[value[Equal First]]|[[error[before[after[Equal[First Last]]]]]|[code[Equal First]]]].
 - left;exists value;split;[exact Equal|constructor;assumption].
 - right;left;exists error,(Response op reply::before),after;split;[cbn[app];congruence|].
   split;[constructor;assumption|exact Last].
 - right;right;exists code;split;[exact Equal|constructor;assumption].
Qed.
Theorem embed_inv A(p:SourceProcessEffects.Program A)trace out:
 Runs(embed p)trace out->exists original,trace=map embedEvent original /\ SourceProcessEffects.Runs p original out.
Proof.
 revert trace out;induction p as[value|error|op next IH|code];intros trace out Run;cbn[embed]in Run.
 - inversion Run;subst;exists[];split;[reflexivity|constructor].
 - inversion Run;subst;exists[];split;[reflexivity|constructor].
 - destruct(call_inv _ _ _ _ _ _ Run)as[reply[rest[Events[Good Next]]]].
   destruct(IH reply rest out Next)as[original[Rest Old]].
   exists((op,reply)::original);split;[rewrite Events,Rest;reflexivity|constructor;assumption].
 - inversion Run;subst;exists[];split;[reflexivity|constructor].
Qed.
CoInductive NoExit{A}:Program A->Prop:=
 |ReturnNoExit:forall value,NoExit(Return value)
 |RaiseNoExit:forall error,NoExit(Raise error)
 |PanicNoExit:forall message,NoExit(Panic message)
 |CallNoExit:forall k(op:Op k)next,(forall reply,NoExit(next reply))->NoExit(Call op next).
Theorem no_exit A(p:Program A)trace code:NoExit p->~Runs p trace(Halted code).
Proof.
 intros Good Run;remember(Halted code)as outcome eqn:Equal;revert code Equal Good.
 induction Run;intros result Equal Good;inversion Equal;subst;inversion Good;subst.
 repeat match goal with E:existT ?P ?k ?x=existT ?P ?k ?y|-_=>
  apply(Eqdep_dec.inj_pair2_eq_dec Kind kind_eq_dec)in E end.
 subst;eapply IHRun;eauto.
Qed.
End SourceIOTraceFacts.
Print Assumptions SourceIOTraceFacts.bind_inv.
Print Assumptions SourceIOTraceFacts.catch_inv.
Print Assumptions SourceIOTraceFacts.embed_inv.
Print Assumptions SourceIOTraceFacts.no_exit.
