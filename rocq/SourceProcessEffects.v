(** Finite effect traces for the pinned CLI wrapper. Requests record the
    actual success/error reply; a process exit is terminal and cannot be
    caught as an IO error. This is the source control semantics, not a
    claim about native allocation, OS streams, or compiled Lean code. *)
From Stdlib Require Import Lists.List.
Import ListNotations.
Unset Implicit Arguments.
Module SourceProcessEffects.
Definition Text:=list nat.
Inductive Op:=MakeDrain|SetEnv(key value:Text)|GetStdout|GetStderr
 |FlushStdout|FlushStderr|ReadDrain|CallDrain|WriteStdout(text:Text)|WriteStderr(text:Text).
Definition Reply:=(Text+unit)%type.
Definition fallible op:=match op with MakeDrain|GetStdout|GetStderr|ReadDrain=>false|_=>true end.
Definition GoodReply op(reply:Reply):=match reply with inl _=>fallible op=true|inr _=>True end.
Inductive Program(A:Type):Type:=Return(value:A)|Raise(error:Text)
 |Call(op:Op)(next:Reply->Program A)|Exit(code:nat).
Arguments Return{A} _.
Arguments Raise{A} _.
Arguments Call{A} _ _.
Arguments Exit{A} _.
Fixpoint bind{A B}(p:Program A)(k:A->Program B):Program B:=match p with
 |Return v=>k v|Raise e=>Raise e|Exit n=>Exit n|Call op next=>Call op(fun r=>bind(next r)k)end.
Fixpoint catch{A}(p:Program A)(handler:Text->Program A):Program A:=match p with
 |Return v=>Return v|Raise e=>handler e|Exit n=>Exit n|Call op next=>Call op(fun r=>catch(next r)handler)end.
Definition request op:Program unit:=Call op(fun r=>match r with inl e=>Raise e|inr u=>Return u end).
Inductive Outcome(A:Type):Type:=Normal(value:A)|Fault(error:Text)|Halted(code:nat).
Arguments Normal{A} _.
Arguments Fault{A} _.
Arguments Halted{A} _.
Definition Trace:=list(Op*Reply).
Inductive Runs{A}:Program A->Trace->Outcome A->Prop:=
 |Done:forall v,Runs(Return v)[](Normal v)
 |Failed:forall e,Runs(Raise e)[](Fault e)
 |Exited:forall code,Runs(Exit code)[](Halted code)
 |Replied:forall op next reply trace out,GoodReply op reply->Runs(next reply)trace out->Runs(Call op next)((op,reply)::trace)out.
Theorem request_ok op:Runs(request op)[(op,inr tt)](Normal tt).
Proof. constructor;constructor. Qed.
Theorem request_error op e:fallible op=true->Runs(request op)[(op,inl e)](Fault e).
Proof. intro Fallible;constructor;[exact Fallible|constructor]. Qed.
Theorem bind_normal A B(p:Program A)(k:A->Program B)before value after out:
 Runs p before(Normal value)->Runs(k value)after out->Runs(bind p k)(before++after)out.
Proof. intro Run;remember(Normal value)as outcome eqn:Equal;revert value Equal.
 induction Run;intros returned Equal Next;inversion Equal;subst;cbn[bind app];[exact Next|econstructor;[eassumption|eapply IHRun;eauto]]. Qed.
Theorem bind_fault A B(p:Program A)(k:A->Program B)trace error:
 Runs p trace(Fault error)->Runs(bind p k)trace(Fault error).
Proof. intro Run;remember(Fault error)as outcome eqn:Equal;revert error Equal.
 induction Run;intros thrown Equal;inversion Equal;subst;cbn[bind];constructor;eauto. Qed.
Theorem bind_exit A B(p:Program A)(k:A->Program B)trace code:
 Runs p trace(Halted code)->Runs(bind p k)trace(Halted code).
Proof. intro Run;remember(Halted code)as outcome eqn:Equal;revert code Equal.
 induction Run;intros exited Equal;inversion Equal;subst;cbn[bind];constructor;eauto. Qed.
Theorem catch_normal A(p:Program A)(handler:Text->Program A)trace value:
 Runs p trace(Normal value)->Runs(catch p handler)trace(Normal value).
Proof. intro Run;remember(Normal value)as outcome eqn:Equal;revert value Equal.
 induction Run;intros returned Equal;inversion Equal;subst;cbn[catch];constructor;eauto. Qed.
Theorem catch_fault A(p:Program A)(handler:Text->Program A)before error after out:
 Runs p before(Fault error)->Runs(handler error)after out->Runs(catch p handler)(before++after)out.
Proof. intro Run;remember(Fault error)as outcome eqn:Equal;revert error Equal.
 induction Run;intros thrown Equal Next;inversion Equal;subst;cbn[catch app];[exact Next|econstructor;[eassumption|eapply IHRun;eauto]]. Qed.
Theorem catch_exit A(p:Program A)(handler:Text->Program A)trace code:
 Runs p trace(Halted code)->Runs(catch p handler)trace(Halted code).
Proof. intro Run;remember(Halted code)as outcome eqn:Equal;revert code Equal.
 induction Run;intros exited Equal;inversion Equal;subst;cbn[catch];constructor;eauto. Qed.
End SourceProcessEffects.
Print Assumptions SourceProcessEffects.bind_normal.
Print Assumptions SourceProcessEffects.catch_fault.
