(** A source lock call whose mutex is free and whose caller can request
    it executes the actual request and acquisition. Acquisition derives
    empty transaction and ownership for the following queue instruction. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerMutex SourceSchedulerDeferredLock SourceSchedulerDeferredLockCaller
 SourceSchedulerDeferredLockedEntry SourceSchedulerDeferredActions SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs
 SourceSchedulerActorQuiet SourceSchedulerFramedEntry SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerLockFramedProgress.
Definition Ready who mutex:=SourceSchedulerMutex.threads mutex who=SourceSchedulerMutex.Idle\/
 SourceSchedulerMutex.threads mutex who=SourceSchedulerMutex.Released.
Theorem request who mutex:Ready who mutex->SourceSchedulerMutex.begin who mutex=Some(SourceSchedulerMutex.local mutex who SourceSchedulerMutex.Acquiring).
Proof. intros[Idle|Released];unfold SourceSchedulerMutex.begin;[rewrite Idle|rewrite Released];reflexivity. Qed.
Section Payload.
Context(V:Type)(who:nat).
Definition mutex(s:SourceSchedulerRawDeferredState.State V):=SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)).
Theorem complete hash base gate ds jobs s next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Lock next))->
 SourceSchedulerMutex.owner(mutex s)=None->Ready who(mutex s)->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out next) /\
 SourceSchedulerRawDeferredState.transaction V out=None /\ SourceSchedulerMutex.owner(mutex out)=Some who /\
 SourceSchedulerFramedEntry.refs V s out /\ SourceSchedulerRawDeferredState.routing V out=SourceSchedulerRawDeferredState.routing V s /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Lock next))(SourceSchedulerDeferredCallerState.Ready V out next).
Proof.
 intros Valid Quiet Free Available.
 set(requested:=SourceSchedulerMutex.local(mutex s)who SourceSchedulerMutex.Acquiring).
 set(middle:=SourceSchedulerDeferredActions.sync V s requested).
 set(claimed:=SourceSchedulerMutex.claim requested who).
 set(out:=SourceSchedulerDeferredActions.sync V middle claimed).
 pose proof(request who(mutex s)Available)as Request.
 change(SourceSchedulerMutex.begin who(mutex s)=Some requested)in Request.
 assert(Acquire:SourceSchedulerMutex.acquire who(mutex middle)=Some claimed).
 { change(SourceSchedulerMutex.acquire who requested=Some claimed).
   unfold SourceSchedulerMutex.acquire,requested;cbn[SourceSchedulerMutex.owner SourceSchedulerMutex.local SourceSchedulerMutex.threads];rewrite Free,SourceSchedulerMutex.same;reflexivity. }
 pose proof(SourceSchedulerDeferredLockCaller.call V who hash base gate ds jobs(SourceSchedulerDeferredLockCaller.mkState V s(SourceSchedulerDeferredLockCaller.Running(SourceDeferredCallerProgram.Lock next)))next requested eq_refl Request)as Call.
 pose proof(SourceSchedulerDeferredLockCaller.one V who hash base gate ds jobs(SourceSchedulerDeferredLockCaller.mkState V s(SourceSchedulerDeferredLockCaller.Running(SourceDeferredCallerProgram.Lock next)))_(conj Valid I)Call)as Started.
 change(SourceSchedulerDeferredLockCaller.Valid V who hash base gate ds jobs(SourceSchedulerDeferredLockCaller.mkState V middle(SourceSchedulerDeferredLockCaller.Waiting next)))in Started.
 pose proof(SourceSchedulerDeferredLockCaller.acquire V who hash base gate ds jobs(SourceSchedulerDeferredLockCaller.mkState V middle(SourceSchedulerDeferredLockCaller.Waiting next))next claimed eq_refl Acquire)as Take.
 pose proof(SourceSchedulerDeferredLockCaller.one V who hash base gate ds jobs _ _ Started Take)as After.
 pose proof(SourceSchedulerDeferredLockedEntry.idle V hash base gate ds jobs middle who claimed(proj1 Started)Acquire)as Idle.
 assert(Run:SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Lock next))(SourceSchedulerDeferredCallerState.Ready V out next)).
 { eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.lock_start|split;intros _;reflexivity|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.lock;exact Call|split;intros _;reflexivity|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.lock;exact Take|split;intros _;reflexivity|].
   eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.lock_done;reflexivity|split;intros _;reflexivity|constructor]. }
 exists out;split;[exact(proj1 After)|split;[eapply SourceSchedulerActorQuiet.history;[exact Run|exact Quiet]|split;[exact Idle|split;[exact(SourceSchedulerDeferredLockedEntry.acquire_owner who _ claimed Acquire)|split;[split;reflexivity|split;[reflexivity|exact Run]]]]]].
Qed.
End Payload.
End SourceSchedulerLockFramedProgress.
Print Assumptions SourceSchedulerLockFramedProgress.complete.
