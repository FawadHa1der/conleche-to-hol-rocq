(** Sequentially consistent value-control protocol for installAndPublish
    and waitDone at one record. Reference operations linearize at the
    atomic value protocol; mutex wait atomically releases/enqueues and
    later reacquires. Spurious wakeups are allowed. Native memory/RC and
    platform condition-variable refinement are separate boundaries. *)
From Stdlib Require Import Lists.List Bool.Bool.
Import ListNotations.
Unset Implicit Arguments.
Module SourceInstallWaitProtocol.
Inductive Lock:=Free|CommitLock|InstallerLock.
Inductive CommitPhase:=Fast|Announce|Acquire|Check|Wait|Sleeping|Unlock|Reset|Returned.
Inductive InstallPhase:=Publish|ReadWait|AcquireSignal|UnlockSignal|Notify|Finished.
Inductive Side:=Commit|Installer|Spurious.
Record State:=mkState{done:bool;announced:bool;lock:Lock;commit:CommitPhase;installer:InstallPhase}.
Definition initial:=mkState false false Free Fast Publish.
Definition next(s:State)c:=mkState(done s)(announced s)(lock s)c(installer s).
Definition installNext(s:State)p:=mkState(done s)(announced s)(lock s)(commit s)p.
Definition tick side s:option State:=match side with
 |Commit=>match commit s with
   |Fast=>Some(next s(if done s then Returned else Announce))
   |Announce=>Some(mkState(done s)true(lock s)Acquire(installer s))
   |Acquire=>match lock s with Free=>Some(mkState(done s)(announced s)CommitLock Check(installer s))|_=>None end
   |Check=>Some(next s(if done s then Unlock else Wait))
   |Wait=>match lock s with CommitLock=>Some(mkState(done s)(announced s)Free Sleeping(installer s))|_=>None end
   |Sleeping=>None
   |Unlock=>match lock s with CommitLock=>Some(mkState(done s)(announced s)Free Reset(installer s))|_=>None end
   |Reset=>Some(mkState(done s)false(lock s)Returned(installer s))
   |Returned=>None end
 |Installer=>match installer s with
   |Publish=>Some(mkState true(announced s)(lock s)(commit s)ReadWait)
   |ReadWait=>Some(installNext s(if announced s then AcquireSignal else Finished))
   |AcquireSignal=>match lock s with Free=>Some(mkState(done s)(announced s)InstallerLock(commit s)UnlockSignal)|_=>None end
   |UnlockSignal=>match lock s with InstallerLock=>Some(mkState(done s)(announced s)Free(commit s)Notify)|_=>None end
   |Notify=>Some(mkState(done s)(announced s)(lock s)(match commit s with Sleeping=>Acquire|c=>c end)Finished)
   |Finished=>None end
 |Spurious=>match commit s with Sleeping=>Some(next s Acquire)|_=>None end end.
Inductive Runs:State->list Side->State->Prop:=
 |refl:forall s,Runs s[]s
 |more:forall s side mid trace out,tick side s=Some mid->Runs mid trace out->Runs s(side::trace)out.
Definition locks:=[Free;CommitLock;InstallerLock].
Definition commits:=[Fast;Announce;Acquire;Check;Wait;Sleeping;Unlock;Reset;Returned].
Definition installers:=[Publish;ReadWait;AcquireSignal;UnlockSignal;Notify;Finished].
Definition sides:=[Commit;Installer;Spurious].
Definition states:=flat_map(fun d=>flat_map(fun a=>flat_map(fun l=>flat_map(fun c=>
 map(fun p=>mkState d a l c p)installers)commits)locks)[false;true])[false;true].
Lemma states_complete s:In s states.
Proof.
 destruct s as[d a l c p];unfold states.
 apply in_flat_map;exists d;split;[destruct d;cbn;auto|].
 apply in_flat_map;exists a;split;[destruct a;cbn;auto|].
 apply in_flat_map;exists l;split;[destruct l;cbn[locks In];auto|].
 apply in_flat_map;exists c;split;[destruct c;cbn[commits In];tauto|].
 apply in_map;destruct p;cbn[installers In];tauto.
Qed.
Lemma sides_complete side:In side sides.
Proof. destruct side;cbn[sides In];auto. Qed.
Definition commitOwn c:=match c with Check|Wait|Unlock=>true|_=>false end.
Definition installOwn p:=match p with UnlockSignal=>true|_=>false end.
Definition active c:=match c with Fast|Announce|Returned=>false|_=>true end.
Definition lockCommit l:=match l with CommitLock=>true|_=>false end.
Definition lockInstaller l:=match l with InstallerLock=>true|_=>false end.
Definition published s:=match installer s with Publish=>negb(done s)|_=>done s end.
Definition waitAllowed s:=match commit s with Wait=>match installer s with Publish|ReadWait|AcquireSignal=>true|_=>false end|_=>true end.
Definition sleepAllowed s:=match commit s,installer s with Sleeping,Finished=>false|_,_=>true end.
Definition returnedValue s:=match commit s with Unlock|Reset|Returned=>done s|_=>true end.
Definition good s:=published s&&Bool.eqb(lockCommit(lock s))(commitOwn(commit s))&&
 Bool.eqb(lockInstaller(lock s))(installOwn(installer s))&&Bool.eqb(announced s)(active(commit s))&&
 waitAllowed s&&sleepAllowed s&&returnedValue s.
Definition checked s side:=if good s then match tick side s with Some out=>good out|None=>true end else true.
Lemma finite_certificate:forallb(fun s=>forallb(checked s)sides)states=true.
Proof. vm_compute;reflexivity. Qed.
Theorem preserved s side out:good s=true->tick side s=Some out->good out=true.
Proof.
 intros Good Step;pose proof finite_certificate as Checked.
 apply forallb_forall with(x:=s)in Checked;[|apply states_complete].
 apply forallb_forall with(x:=side)in Checked;[|apply sides_complete].
 unfold checked in Checked;rewrite Good,Step in Checked;exact Checked.
Qed.
Theorem history s trace out:Runs s trace out->good s=true->good out=true.
Proof.
 intro Run;induction Run as[s|s side mid trace out Step Rest IH];intro Good;[exact Good|apply IH;eapply preserved;eassumption].
Qed.
Theorem initialized trace out:Runs initial trace out->good out=true.
Proof. intro Run;exact(history initial trace out Run eq_refl). Qed.
Definition localStep side s:=match side with
 |Commit=>match commit s with Fast|Announce|Check|Reset=>false|_=>true end
 |Installer=>match installer s with Publish|ReadWait=>false|_=>true end
 |Spurious=>true end.
Definition fieldsChecked s side:=if localStep side s then match tick side s with
 |Some out=>Bool.eqb(done out)(done s)&&Bool.eqb(announced out)(announced s)
 |None=>true end else true.
Lemma finite_fields:forallb(fun s=>forallb(fieldsChecked s)sides)states=true.
Proof. vm_compute;reflexivity. Qed.
Theorem local_fields side s out:localStep side s=true->tick side s=Some out->
 done out=done s /\ announced out=announced s.
Proof.
 intros Local Step;pose proof finite_fields as Checked.
 apply forallb_forall with(x:=s)in Checked;[|apply states_complete].
 apply forallb_forall with(x:=side)in Checked;[|apply sides_complete].
 unfold fieldsChecked in Checked;rewrite Local,Step,andb_true_iff,!Bool.eqb_true_iff in Checked;exact Checked.
Qed.
End SourceInstallWaitProtocol.
Print Assumptions SourceInstallWaitProtocol.initialized.
