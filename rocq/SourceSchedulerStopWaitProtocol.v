(** Finite source-order control for a selected idle worker and the
    stop notifier, allowing other mutex owners and spurious wakeups.
    The stop read snapshots its value before a separate branch step,
    so a false reply may be retained across a later true store.
    This control certificate still requires projection from the complete
    shared worker execution; it is not a native condition-variable proof. *)
From Stdlib Require Import Lists.List Bool.Bool.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerStopWaitProtocol.
Inductive Owner:=Free|WorkerOwner|NotifierOwner|OtherOwner.
Inductive Worker:=Acquire|ReadStop|ReadTrue|ReadFalse|ReadCount|Wait|Sleeping|Reacquire|Unlock|Again.
Inductive Notifier:=Store|AcquireSignal|UnlockSignal|Notify|Finished.
Inductive Side:=WorkerStep(zero:bool)|NotifierStep|OtherAcquire|OtherRelease|Spurious.
Record State:=mkState{stopped:bool;owner:Owner;worker:Worker;notifier:Notifier}.
Definition initial:=mkState false Free Acquire Store.
Definition next s w:=mkState(stopped s)(owner s)w(notifier s).
Definition tick side s:option State:=match side with
 |WorkerStep zero=>match worker s with
   |Acquire=>match owner s with Free=>Some(mkState(stopped s)WorkerOwner ReadStop(notifier s))|_=>None end
   |ReadStop=>Some(next s(if stopped s then ReadTrue else ReadFalse))
   |ReadTrue=>Some(next s Unlock)
   |ReadFalse=>Some(next s ReadCount)
   |ReadCount=>Some(next s(if zero then Wait else Unlock))
   |Wait=>match owner s with WorkerOwner=>Some(mkState(stopped s)Free Sleeping(notifier s))|_=>None end
   |Sleeping=>None
   |Reacquire=>match owner s with Free=>Some(mkState(stopped s)WorkerOwner Unlock(notifier s))|_=>None end
   |Unlock=>match owner s with WorkerOwner=>Some(mkState(stopped s)Free Again(notifier s))|_=>None end
   |Again=>Some(next s Acquire)end
 |NotifierStep=>match notifier s with
   |Store=>Some(mkState true(owner s)(worker s)AcquireSignal)
   |AcquireSignal=>match owner s with Free=>Some(mkState(stopped s)NotifierOwner(worker s)UnlockSignal)|_=>None end
   |UnlockSignal=>match owner s with NotifierOwner=>Some(mkState(stopped s)Free(worker s)Notify)|_=>None end
   |Notify=>Some(mkState(stopped s)(owner s)(match worker s with Sleeping=>Reacquire|w=>w end)Finished)
   |Finished=>None end
 |OtherAcquire=>match owner s with Free=>Some(mkState(stopped s)OtherOwner(worker s)(notifier s))|_=>None end
 |OtherRelease=>match owner s with OtherOwner=>Some(mkState(stopped s)Free(worker s)(notifier s))|_=>None end
 |Spurious=>match worker s with Sleeping=>Some(next s Reacquire)|_=>None end end.
Inductive Runs:State->list Side->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall s side mid events out,tick side s=Some mid->Runs mid events out->Runs s(side::events)out.
Definition owners:=[Free;WorkerOwner;NotifierOwner;OtherOwner].
Definition workers:=[Acquire;ReadStop;ReadTrue;ReadFalse;ReadCount;Wait;Sleeping;Reacquire;Unlock;Again].
Definition notifiers:=[Store;AcquireSignal;UnlockSignal;Notify;Finished].
Definition sides:=[WorkerStep false;WorkerStep true;NotifierStep;OtherAcquire;OtherRelease;Spurious].
Definition states:=flat_map(fun stopped=>flat_map(fun owner=>flat_map(fun worker=>map(fun notifier=>mkState stopped owner worker notifier)notifiers)workers)owners)[false;true].
Lemma states_complete s:In s states.
Proof.
 destruct s as[b o w n];unfold states.
 apply in_flat_map;exists b;split;[destruct b;cbn;auto|].
 apply in_flat_map;exists o;split;[destruct o;cbn[owners In];tauto|].
 apply in_flat_map;exists w;split;[destruct w;cbn[workers In];tauto|].
 apply in_map;destruct n;cbn[notifiers In];tauto.
Qed.
Lemma sides_complete side:In side sides.
Proof. destruct side;try destruct zero;cbn[sides In];tauto. Qed.
Definition workerOwn w:=match w with ReadStop|ReadTrue|ReadFalse|ReadCount|Wait|Unlock=>true|_=>false end.
Definition notifierOwn n:=match n with UnlockSignal=>true|_=>false end.
Definition ownedWorker o:=match o with WorkerOwner=>true|_=>false end.
Definition ownedNotifier o:=match o with NotifierOwner=>true|_=>false end.
Definition published s:=match notifier s with Store=>negb(stopped s)|_=>stopped s end.
Definition waitAllowed s:=match worker s with ReadFalse|ReadCount|Wait=>match notifier s with Store|AcquireSignal=>true|_=>false end|_=>true end.
Definition sleepAllowed s:=match worker s,notifier s with Sleeping,Finished=>false|_,_=>true end.
Definition observedTrue s:=match worker s with ReadTrue=>stopped s|_=>true end.
Definition good s:=published s&&Bool.eqb(ownedWorker(owner s))(workerOwn(worker s))&&Bool.eqb(ownedNotifier(owner s))(notifierOwn(notifier s))&&waitAllowed s&&sleepAllowed s&&observedTrue s.
Definition checked s side:=if good s then match tick side s with Some out=>good out|None=>true end else true.
Lemma finite_certificate:forallb(fun s=>forallb(checked s)sides)states=true.
Proof. vm_compute;reflexivity. Qed.
Theorem one s side out:good s=true->tick side s=Some out->good out=true.
Proof.
 intros Good Step;pose proof finite_certificate as Checked.
 apply forallb_forall with(x:=s)in Checked;[|apply states_complete].
 apply forallb_forall with(x:=side)in Checked;[|apply sides_complete].
 unfold checked in Checked;rewrite Good,Step in Checked;exact Checked.
Qed.
Theorem history s events out:Runs s events out->good s=true->good out=true.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;[exact Before|exact H]]. Qed.
Theorem initialized events out:Runs initial events out->good out=true.
Proof. intro Run;eapply history;[exact Run|reflexivity]. Qed.
Theorem no_lost_wakeup s:good s=true->notifier s=Finished->worker s<>Sleeping.
Proof.
 intros Good Finished Sleeping;unfold good in Good;rewrite !andb_true_iff in Good.
 assert(Allowed:sleepAllowed s=true)by tauto;unfold sleepAllowed in Allowed;rewrite Finished,Sleeping in Allowed;discriminate.
Qed.
Theorem after_signal events s:Runs initial events s->notifier s=Finished->worker s<>Sleeping.
Proof. intro Run;apply no_lost_wakeup;exact(initialized events s Run). Qed.
End SourceSchedulerStopWaitProtocol.
Print Assumptions SourceSchedulerStopWaitProtocol.after_signal.
