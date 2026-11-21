(** Literal source-call order for release, popDeferred and deferRecord.
    Typed primitive continuations keep the unlocked count result separate
    from the later locked minimum removal. The operational interpretation
    of these calls is supplied by the raw-reference/mutex layer. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDeferredCallerProgram.
Inductive Program:=Return(answer:option nat)
 |ReadCount(next:nat->Program)
 |Lock(next:Program)
 |Insert(records:list nat)(next:Program)
 |Remove(next:option nat->Program)
 |AddCount(amount:nat)(next:Program)
 |SubtractCount(next:Program)
 |Unlock(next:Program)
 |NotifyOne(next:Program).
Fixpoint notify(amount:nat)(next:Program):Program:=match amount with
 |0=>next|S rest=>NotifyOne(notify rest next)end.
Definition enqueue records answer notifications:=
 Lock(Insert records(AddCount(length records)(Unlock(notify notifications(Return answer))))).
Definition release(local:list nat):=match local with
 |[]=>Return None|[first]=>Return(Some first)
 |first::second::rest=>enqueue(second::rest)(Some first)(length(second::rest))end.
Definition defer key:=enqueue[key]None 1.
Definition pop:=ReadCount(fun value=>if value=?0 then Return None else
 Lock(Remove(fun answer=>match answer with
 |None=>Unlock(Return None)
 |Some key=>SubtractCount(Unlock(Return(Some key)))end))).
Inductive Event:=CountRead(value:nat)|Locked|Inserted(records:list nat)
 |Removed(answer:option nat)|Added(amount:nat)|Subtracted|Unlocked|Notified.
Inductive Step:Program->Event->Program->Prop:=
 |read:forall next value,Step(ReadCount next)(CountRead value)(next value)
 |lock:forall next,Step(Lock next)Locked next
 |insert:forall records next,Step(Insert records next)(Inserted records)next
 |remove:forall next answer,Step(Remove next)(Removed answer)(next answer)
 |add:forall amount next,Step(AddCount amount next)(Added amount)next
 |subtract:forall next,Step(SubtractCount next)Subtracted next
 |unlock:forall next,Step(Unlock next)Unlocked next
 |notify_one:forall next,Step(NotifyOne next)Notified next.
Inductive Runs:Program->list Event->Program->Prop:=
 |done:forall p,Runs p[]p
 |more:forall p event mid events out,Step p event mid->Runs mid events out->Runs p(event::events)out.
Lemma append p first mid second out:Runs p first mid->Runs mid second out->Runs p(first++second)out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem notifications amount next:Runs(notify amount next)(repeat Notified amount)next.
Proof. induction amount;[constructor|cbn[notify repeat];eapply more;[constructor|exact IHamount]]. Qed.
Theorem enqueued records answer notices:Runs(enqueue records answer notices)
 ([Locked;Inserted records;Added(length records);Unlocked]++repeat Notified notices)(Return answer).
Proof.
 unfold enqueue;cbn[app];do 4(eapply more;[constructor|]);apply notifications.
Qed.
Theorem zero_read:Runs pop[CountRead 0](Return None).
Proof. eapply more;[constructor|constructor]. Qed.
Theorem empty_pop value:value<>0->Runs pop[CountRead value;Locked;Removed None;Unlocked](Return None).
Proof.
 intro Nonzero;unfold pop;eapply more;[constructor|];apply Nat.eqb_neq in Nonzero;rewrite Nonzero.
 do 3(eapply more;[constructor|]);constructor.
Qed.
Theorem nonempty_pop value key:value<>0->Runs pop[CountRead value;Locked;Removed(Some key);Subtracted;Unlocked](Return(Some key)).
Proof.
 intro Nonzero;unfold pop;eapply more;[constructor|];apply Nat.eqb_neq in Nonzero;rewrite Nonzero.
 do 4(eapply more;[constructor|]);constructor.
Qed.
End SourceDeferredCallerProgram.
Print Assumptions SourceDeferredCallerProgram.enqueued.
Print Assumptions SourceDeferredCallerProgram.nonempty_pop.
