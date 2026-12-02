(** Task observations used by ParInstall's deferred report and exit drain.
    Wait returns the task's Except result; an error is data, not an IO throw.
    This command layer retains observed replies. Its connection to actual
    worker completion and native task storage is a separate obligation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelTaskEffects.
Definition Reply:=(list nat+SourceStats.WStats)%type.
Inductive Program(A:Type):Type:=
 |Return(value:A)
 |HasFinished(task:nat)(next:bool->Program A)
 |Wait(task:nat)(next:Reply->Program A)
 |GetSelf(next:SourceStats.WStats->Program A).
Arguments Return{A} _.
Arguments HasFinished{A} _ _.
Arguments Wait{A} _ _.
Arguments GetSelf{A} _.
Fixpoint bind{A B}(p:Program A)(next:A->Program B):Program B:=match p with
 |Return value=>next value
 |HasFinished task k=>HasFinished task(fun reply=>bind(k reply)next)
 |Wait task k=>Wait task(fun reply=>bind(k reply)next)
 |GetSelf k=>GetSelf(fun reply=>bind(k reply)next)end.
Inductive Event:=Finished(task:nat)(answer:bool)|Waited(task:nat)(answer:Reply)|SelfRead(answer:SourceStats.WStats).
Inductive Runs{A}:Program A->list Event->A->Prop:=
 |done:forall value,Runs(Return value)[]value
 |finished:forall task next answer events value,Runs(next answer)events value->
   Runs(HasFinished task next)(Finished task answer::events)value
 |waited:forall task next answer events value,Runs(next answer)events value->
   Runs(Wait task next)(Waited task answer::events)value
 |self:forall next answer events value,Runs(next answer)events value->
   Runs(GetSelf next)(SelfRead answer::events)value.
Theorem finished_inv A task next events value:
 Runs(@HasFinished A task next)events value->exists answer rest,
 events=Finished task answer::rest /\ Runs(next answer)rest value.
Proof. intro Actual;inversion Actual;subst;eexists;eexists;split;[reflexivity|eassumption]. Qed.
Theorem wait_inv A task next events value:
 Runs(@Wait A task next)events value->exists answer rest,
 events=Waited task answer::rest /\ Runs(next answer)rest value.
Proof. intro Actual;inversion Actual;subst;eexists;eexists;split;[reflexivity|eassumption]. Qed.
Theorem self_inv A next events value:
 Runs(@GetSelf A next)events value->exists answer rest,
 events=SelfRead answer::rest /\ Runs(next answer)rest value.
Proof. intro Actual;inversion Actual;subst;eexists;eexists;split;[reflexivity|eassumption]. Qed.
Theorem bind_inv A B(p:Program A)(next:A->Program B)events value:
 Runs(bind p next)events value->exists answer first last,
 events=first++last /\ Runs p first answer /\ Runs(next answer)last value.
Proof.
 revert events value;induction p as[answer|task k IH|task k IH|k IH];intros events value Actual;cbn[bind]in Actual.
 - exists answer,[],events;split;[reflexivity|split;[constructor|exact Actual]].
 - destruct(finished_inv _ _ _ _ _ Actual)as[reply[tail[Trace Run]]].
   destruct(IH _ _ _ Run)as[answer[first[last[Events[First Last]]]]].
   exists answer,(Finished task reply::first),last;split;[cbn[app];congruence|split;[constructor;exact First|exact Last]].
 - destruct(wait_inv _ _ _ _ _ Actual)as[reply[tail[Trace Run]]].
   destruct(IH _ _ _ Run)as[answer[first[last[Events[First Last]]]]].
   exists answer,(Waited task reply::first),last;split;[cbn[app];congruence|split;[constructor;exact First|exact Last]].
 - destruct(self_inv _ _ _ _ Actual)as[reply[tail[Trace Run]]].
   destruct(IH _ _ _ Run)as[answer[first[last[Events[First Last]]]]].
   exists answer,(SelfRead reply::first),last;split;[cbn[app];congruence|split;[constructor;exact First|exact Last]].
Qed.
End SourceParallelTaskEffects.
