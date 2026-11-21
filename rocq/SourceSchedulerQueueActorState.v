(** Simultaneous queue callers have private program controls and one shared
    physical scheduler state. Updating one actor changes only that actor's
    local control; every other caller observes the same updated shared state. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerDeferredCallerState SourceSchedulerCountReadCaller SourceSchedulerTreeModifyCaller
 SourceSchedulerCountModifyCaller SourceSchedulerDeferredLockCaller SourceSchedulerRawDeferredState SourceSchedulerActorQuiet SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorState.
Inductive Local:=Ready(program:SourceDeferredCallerProgram.Program)
 |Reading(control:SourceSchedulerCountReadCaller.Control)
 |Tree(control:SourceSchedulerTreeModifyCaller.Control)
 |Counting(control:SourceSchedulerCountModifyCaller.Control)
 |Locking(control:SourceSchedulerDeferredLockCaller.Control).
Section Payload.
Context(V:Type).
Definition assemble(shared:SourceSchedulerRawDeferredState.State V)(local:Local):SourceSchedulerDeferredCallerState.State V:=match local with
 |Ready program=>SourceSchedulerDeferredCallerState.Ready V shared program
 |Reading control=>SourceSchedulerDeferredCallerState.Reading V(SourceSchedulerCountReadCaller.mkState V shared control)
 |Tree control=>SourceSchedulerDeferredCallerState.Tree V(SourceSchedulerTreeModifyCaller.mkState V shared control)
 |Counting control=>SourceSchedulerDeferredCallerState.Counting V(SourceSchedulerCountModifyCaller.mkState V shared control)
 |Locking control=>SourceSchedulerDeferredCallerState.Locking V(SourceSchedulerDeferredLockCaller.mkState V shared control)end.
Definition local(s:SourceSchedulerDeferredCallerState.State V):Local:=match s with
 |SourceSchedulerDeferredCallerState.Ready _ _ program=>Ready program
 |SourceSchedulerDeferredCallerState.Reading _ state=>Reading(SourceSchedulerCountReadCaller.control V state)
 |SourceSchedulerDeferredCallerState.Tree _ state=>Tree(SourceSchedulerTreeModifyCaller.control V state)
 |SourceSchedulerDeferredCallerState.Counting _ state=>Counting(SourceSchedulerCountModifyCaller.control V state)
 |SourceSchedulerDeferredCallerState.Locking _ state=>Locking(SourceSchedulerDeferredLockCaller.control V state)end.
Theorem shared_at shared control:SourceSchedulerDeferredCallerState.shared V(assemble shared control)=shared.
Proof. destruct control;reflexivity. Qed.
Theorem local_at shared control:local(assemble shared control)=control.
Proof. destruct control;reflexivity. Qed.
Theorem reconstructed s:assemble(SourceSchedulerDeferredCallerState.shared V s)(local s)=s.
Proof. destruct s as[shared program|[shared control]|[shared control]|[shared control]|[shared control]];reflexivity. Qed.
Definition rebase(s:SourceSchedulerDeferredCallerState.State V)shared:=assemble shared(local s).
Record State:=mkState{shared:SourceSchedulerRawDeferredState.State V;actors:nat->Local}.
Definition caller who s:=assemble(shared s)(actors s who).
Definition initial hash base gate ds jobs programs:=mkState(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)(fun who=>Ready(programs who)).
Definition select who s out:=mkState(SourceSchedulerDeferredCallerState.shared V out)(fun other=>if other=?who then local out else actors s other).
Theorem selected who s out:caller who(select who s out)=out.
Proof. unfold caller,select;cbn[shared actors];rewrite Nat.eqb_refl;apply reconstructed. Qed.
Theorem other who s out observer:observer<>who->caller observer(select who s out)=rebase(caller observer s)(SourceSchedulerDeferredCallerState.shared V out).
Proof. intro Different;unfold caller,select,rebase;cbn[shared actors];apply Nat.eqb_neq in Different;rewrite Different,local_at;reflexivity. Qed.
Theorem shared_caller who s:SourceSchedulerDeferredCallerState.shared V(caller who s)=shared s.
Proof. apply shared_at. Qed.
Definition Valid hash base gate ds jobs s:=forall who,SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs(caller who s).
Definition Quiet s:=forall who,SourceSchedulerActorQuiet.Valid V who(caller who s).
Theorem initialized hash base gate ds jobs programs:Valid hash base gate ds jobs(initial hash base gate ds jobs programs).
Proof. intro who;apply SourceSchedulerDeferredCallerState.initialized. Qed.
Theorem initially_quiet hash base gate ds jobs programs:Quiet(initial hash base gate ds jobs programs).
Proof. intro who;apply SourceSchedulerActorQuiet.initialized. Qed.
Theorem caller_shared_valid who hash base gate ds jobs s:
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs s->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(SourceSchedulerDeferredCallerState.shared V s).
Proof. destruct s;intro Before;[exact Before|exact(proj1 Before)|exact(proj1 Before)|exact(proj1 Before)|exact(proj1 Before)]. Qed.
Theorem shared_valid hash base gate ds jobs s:Valid hash base gate ds jobs s->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(shared s).
Proof. intro Before;rewrite<-(shared_caller 0 s);eapply caller_shared_valid;exact(Before 0). Qed.
End Payload.
End SourceSchedulerQueueActorState.
Print Assumptions SourceSchedulerQueueActorState.initialized.
Print Assumptions SourceSchedulerQueueActorState.initially_quiet.
