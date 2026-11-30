(** The source installer reads commitWait after publishing its record.
    The retained reply decides whether to execute lock/unlock/notifyOne.
    Both branches execute a new actual shared-reference get. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefGetCall SourceSchedulerMutex SourceSchedulerMutexFinite SourceCommitSignalMutex.
Unset Implicit Arguments.
Module SourceCommitWaitSignal.
Definition Ref:=SourceTypedRefProtocol.State nat unit.
Inductive Run who key:Ref->SourceSchedulerMutex.State->Ref->SourceSchedulerMutex.State->Prop:=
 |skip:forall ref mutex events out value,SourceTypedRefGetCall.Call nat unit who ref events out value->value<>S key->Run who key ref mutex out mutex
 |signal:forall ref mutex events out next,SourceTypedRefGetCall.Call nat unit who ref events out(S key)->SourceCommitSignalMutex.Run who mutex next->Run who key ref mutex out next.
Theorem complete who key ref mutex value:SourceTypedRefProtocol.Good value ref->SourceTypedRefGetCall.Available nat unit who ref->
 SourceSchedulerMutex.Valid mutex->SourceSchedulerMutexFinite.Good mutex->SourceCommitSignalMutex.Free who mutex->SourceSchedulerMutex.owner mutex=None->
 exists out next,Run who key ref mutex out next /\
 SourceTypedRefGetCall.Available nat unit who out /\ (exists last,SourceTypedRefProtocol.Good last out) /\
 SourceSchedulerMutex.Valid next /\ SourceSchedulerMutexFinite.Good next /\ SourceCommitSignalMutex.Free who next /\ SourceSchedulerMutex.owner next=None.
Proof.
 intros Good Available Valid Finite Free Owner.
 destruct(SourceTypedRefGetCall.complete nat unit who ref value Good Available)as(events & out & answer & Call & Bound & After & Last).
 destruct(Nat.eq_dec answer(S key))as[Equal|Different].
 - subst answer;destruct(SourceCommitSignalMutex.complete who mutex Valid Finite Free Owner)as(next & Signal & NextValid & NextFinite & NextOwner & NextPhase).
   exists out,next;split;[eapply signal;[exact Call|exact Signal]|split;[exact After|split;[exact Last|split;[exact NextValid|split;[exact NextFinite|split;[right;exact NextPhase|exact NextOwner]]]]]].
 - exists out,mutex;split;[eapply skip;[exact Call|exact Different]|split;[exact After|split;[exact Last|split;[exact Valid|split;[exact Finite|split;assumption]]]]].
Qed.
End SourceCommitWaitSignal.
Print Assumptions SourceCommitWaitSignal.complete.
