(** The literal queue programs request the mutex while free, perform tree
    and count writes while held, and unlock before returning or notifying.
    Every read/removal continuation preserves this structural discipline. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceDeferredCallerLockGrammar.
Inductive Mode:=Free|Held.
Inductive Typed:Mode->SourceDeferredCallerProgram.Program->Prop:=
 |returned:forall result,Typed Free(SourceDeferredCallerProgram.Return result)
 |read:forall next,(forall value,Typed Free(next value))->Typed Free(SourceDeferredCallerProgram.ReadCount next)
 |lock:forall next,Typed Held next->Typed Free(SourceDeferredCallerProgram.Lock next)
 |insert:forall records next,Typed Held next->Typed Held(SourceDeferredCallerProgram.Insert records next)
 |remove:forall next,(forall answer,Typed Held(next answer))->Typed Held(SourceDeferredCallerProgram.Remove next)
 |add:forall amount next,Typed Held next->Typed Held(SourceDeferredCallerProgram.AddCount amount next)
 |subtract:forall next,Typed Held next->Typed Held(SourceDeferredCallerProgram.SubtractCount next)
 |unlock:forall next,Typed Free next->Typed Held(SourceDeferredCallerProgram.Unlock next)
 |notify:forall next,Typed Free next->Typed Free(SourceDeferredCallerProgram.NotifyOne next).
Definition after mode event:=match event with
 |SourceDeferredCallerProgram.Locked=>Held|SourceDeferredCallerProgram.Unlocked=>Free|_=>mode end.
Theorem one mode program event next:SourceDeferredCallerProgram.Step program event next->Typed mode program->Typed(after mode event)next.
Proof. intro Run;destruct Run;intro Before;inversion Before;subst;cbn[after];auto. Qed.
Fixpoint final mode events:=match events with nil=>mode|event::rest=>final(after mode event)rest end.
Theorem history mode program events next:SourceDeferredCallerProgram.Runs program events next->Typed mode program->Typed(final mode events)next.
Proof. intro Run;revert mode;induction Run;intros mode Before;[exact Before|apply IHRun;eapply one;[exact H|exact Before]]. Qed.
Theorem return_free mode answer:Typed mode(SourceDeferredCallerProgram.Return answer)->mode=Free.
Proof. intro Before;inversion Before;reflexivity. Qed.
Theorem notifications amount next:Typed Free next->Typed Free(SourceDeferredCallerProgram.notify amount next).
Proof. induction amount;intro Before;[exact Before|apply notify;apply IHamount;exact Before]. Qed.
Theorem enqueued records answer notices:Typed Free(SourceDeferredCallerProgram.enqueue records answer notices).
Proof. apply lock;apply insert;apply add;apply unlock;apply notifications;apply returned. Qed.
Theorem deferred key:Typed Free(SourceDeferredCallerProgram.defer key).
Proof. apply enqueued. Qed.
Theorem released local:Typed Free(SourceDeferredCallerProgram.release local).
Proof. destruct local as[|first[|second rest]];[apply returned|apply returned|apply enqueued]. Qed.
Theorem popped:Typed Free SourceDeferredCallerProgram.pop.
Proof.
 apply read;intro value;destruct(value=?0);[apply returned|apply lock;apply remove;intro answer;destruct answer].
 - apply subtract;apply unlock;apply returned.
 - apply unlock;apply returned.
Qed.
End SourceDeferredCallerLockGrammar.
Print Assumptions SourceDeferredCallerLockGrammar.history.
Print Assumptions SourceDeferredCallerLockGrammar.popped.
