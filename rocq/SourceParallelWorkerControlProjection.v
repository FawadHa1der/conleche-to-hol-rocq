(** Project literal nextReady and workerLoop events from the existing
    source PCs. A fixed pair of adjacent PCs determines the observation.
    CursorSelected already includes local selection or the old cursor
    reply. Its next instruction checks bounds without repeating selection.
    HeldCount retains its reply until it chooses wait or unlock. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats
 SourceParallelWorkerClaimMachine SourceParallelWorkerClaimAllocation
 SourceParallelWorkerRefinedFoundation SourceParallelInstallTaskOrigins
 SourceParallelInstallSpawnPrefix SourceParallelWorkerStopSuffix
 SourceParallelRefinedNotificationTransport SourceSchedulerWorkerControl
 SourceSchedulerWorkerTrace SourceSchedulerNextReadyControl
 SourceSchedulerQueueActorHeldReadPhases SourceSchedulerCursorCalls.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerControlProjection.
Module W:=SourceParallelWorkerClaimMachine.
Module Allocation:=SourceParallelWorkerClaimAllocation.
Module R:=SourceParallelWorkerRefinedFoundation.
Module O:=SourceParallelInstallTaskOrigins.
Module SP:=SourceParallelInstallSpawnPrefix.
Module SS:=SourceParallelWorkerStopSuffix.
Module NT:=SourceParallelRefinedNotificationTransport.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module WC:=SourceSchedulerWorkerControl.
Module WT:=SourceSchedulerWorkerTrace.
Module N:=SourceSchedulerNextReadyControl.
Local Notation T := SourceStats.WStats.
Definition Event := WC.Event T.
Local Notation ready := (WC.ReadyEvent T).
Local Notation state := (WC.mkState T).
Local Notation runs := (WT.Runs T).

Definition initial birth:=
 let code:=O.code birth in
 state (O.timing code) (O.continuation code) (O.low code) (O.high code) WC.Choose.

Definition search timing low high phase :=
 WC.after_ready T timing (N.mkState low high phase).

Definition legacy n pc := match pc with
 |W.Loop timing cont low high =>state timing cont low high WC.Choose
 |W.TakeBegin timing cont low high key
 |W.TakeWaiting timing cont low high key
 |W.TakeReply timing cont low high key _ =>state timing cont low high (WC.Take key)
 |W.StopBegin timing low high
 |W.StopWaiting timing low high =>search timing low high N.Stop
 |W.PopBoundary timing low high
 |W.PopRunning timing low high =>search timing low high N.Pop
 |W.CursorBoundary timing low high =>search timing low high N.Cursor
 |W.CursorWaiting timing low high =>search timing low high N.Claim
 |W.CursorSelected timing low high key =>
    WC.after_ready T timing (N.selected n key (Datatypes.S low) high)
 |W.CountWaiting timing low high key =>search timing low high (N.Count key)
 |W.WaitBoundary timing low high =>search timing low high N.Request
 |W.InstallBoundary timing cont low high key =>state timing cont low high (WC.Install key)
 |W.Returning timing low high =>state timing None low high WC.Finished
 end.

Definition control n pc:=match pc with
 |R.Legacy old=>legacy n old
 |R.Idle timing low high phase=>search timing low high
   (match phase with
    |R.LockBegin=>N.Request
    |R.LockPending=>N.Acquiring
    |R.LockedStopBegin|R.LockedStopPending=>N.LockedStop
    |R.HeldCount _=>N.LockedCount
    |R.UnlockBegin=>N.Unlock
    |R.Sleeping=>N.Sleeping
    |R.Reacquiring=>N.Reacquiring
    end)
 end.

Definition old_events before after : list Event:=match before,after with
 |W.Loop _ _ _ _,W.TakeBegin _ _ _ _ _
 |W.Loop _ _ _ _,W.StopBegin _ _ _=>[WC.Selected T]
 |W.TakeBegin _ _ _ _ _,W.Loop _ _ _ _=>[WC.Taken T false]
 |W.TakeReply _ _ _ _ _ answer,W.InstallBoundary _ _ _ _ _
 |W.TakeReply _ _ _ _ _ answer,W.Loop _ _ _ _=>[WC.Taken T answer]
 |W.StopWaiting _ _ _,W.Returning _ _ _=>[ready (N.ReadStop true)]
 |W.StopWaiting _ _ _,W.PopBoundary _ _ _=>[ready (N.ReadStop false)]
 |W.PopRunning _ _ _,W.TakeBegin _ _ _ _ key=>[ready (N.Popped (Some key))]
 |W.PopRunning _ _ _,W.CursorBoundary _ _ _=>[ready (N.Popped None)]
 |W.CursorBoundary _ _ _,W.CursorSelected _ _ _ _=>[ready N.SelectLocal]
 |W.CursorBoundary _ _ _,W.CursorWaiting _ _ _=>[ready N.StartClaim]
 |W.CursorWaiting _ _ _,W.CursorSelected _ _ _ key=>[ready (N.Claimed key)]
 |W.CountWaiting _ _ _ _,W.TakeBegin _ _ _ _ _=>[ready (N.Decremented true)]
 |W.CountWaiting _ _ _ _,W.StopBegin _ _ _=>[ready (N.Decremented false)]
 |_,_=>[]
 end.

Definition events before after : list Event:=match before,after with
 |R.Legacy a,R.Legacy b=>old_events a b
 |R.Idle _ _ _ R.LockBegin,R.Idle _ _ _ R.LockPending=>[ready N.Requested]
 |R.Idle _ _ _ R.LockPending,R.Idle _ _ _ R.LockedStopBegin=>[ready N.Acquired]
 |R.Idle _ _ _ R.LockedStopPending,R.Idle _ _ _ R.UnlockBegin=>[ready (N.ReadStop true)]
 |R.Idle _ _ _ R.LockedStopPending,R.Idle _ _ _ (R.HeldCount _)=>[ready (N.ReadStop false)]
 |R.Idle _ _ _ (R.HeldCount _),R.Idle _ _ _ (R.HeldCount _)=>[]
 |R.Idle _ _ _ (R.HeldCount (L.DoneRead value)),R.Idle _ _ _ R.Sleeping=>
   [ready (N.ReadCount value);ready N.Waited]
 |R.Idle _ _ _ (R.HeldCount (L.DoneRead value)),R.Idle _ _ _ R.UnlockBegin=>
   [ready (N.ReadCount value)]
 |R.Idle _ _ _ R.UnlockBegin,R.Legacy (W.StopBegin _ _ _)=>[ready N.Unlocked]
 |R.Idle _ _ _ R.Sleeping,R.Idle _ _ _ R.Reacquiring=>[ready N.Woken]
 |R.Idle _ _ _ R.Reacquiring,R.Idle _ _ _ R.UnlockBegin=>[ready N.Acquired]
 |_,_=>[]
 end.

(** Reading a repeated PC records no event. Only a Loop *transition*
    to a take or a stop check selects a new iteration. *)
Definition observe (before after:option R.Task):list Event:=match before,after with
 |Some a,Some b=>events (R.taskPC a) (R.taskPC b)
 |_,_=>[]
 end.

Lemma no_event t : observe t t=[].
Proof.
 destruct t as [[birth [pc|timing low high pc]]|].
 - destruct pc;reflexivity.
 - destruct pc as [| | | |read| | |];try reflexivity;destruct read;reflexivity.
 - reflexivity.
Qed.

Definition endpoint n t:=control n (R.taskPC t).
Definition Link n (before:option R.Task) log (after:option R.Task):Prop:=
 match before,after with
 |None,None=>log=[]
 |None,Some t=>runs n (initial (R.origin t)) log (endpoint n t)
 |Some _,None=>False
 |Some a,Some b=>R.origin b=R.origin a /\ runs n (endpoint n a) log (endpoint n b)
 end.

Lemma same n t : Link n t [] t.
Proof. destruct t;[split;[reflexivity|constructor]|reflexivity]. Qed.

Lemma unchanged n t : Link n t (observe t t) t.
Proof. rewrite no_event. apply same. Qed.

Lemma join n a b c first last :
 Link n a first b -> Link n b last c -> Link n a (first++last) c.
Proof.
 destruct a as [a|],b as [b|],c as [c|];cbn [Link];intros First Last;try contradiction.
 - destruct First as [AB Earlier]. destruct Last as [BC Later].
   split;[exact (eq_trans BC AB)|eapply WT.append;eassumption].
 - destruct Last as [BC Later]. rewrite BC. eapply WT.append;eassumption.
 - subst first. exact Last.
 - subst first. exact Last.
Qed.

Definition Logs:=nat->list Event.
Definition empty : Logs:=fun _=>[].
Definition plus (first last:Logs):Logs:=fun observer=>first observer++last observer.
Definition record (before after:nat->option R.Task):Logs:=
 fun observer=>observe (before observer) (after observer).
Definition Aligned n (before:nat->option R.Task) (log:Logs) (after:nat->option R.Task):=
 forall observer,Link n (before observer) (log observer) (after observer).

(** One shared witness fixes all the primitive intermediate states
    and all observers' projections simultaneously. *)
Section Capture.
Context {A:Type}.
Variable step:A->nat->A->Prop.
Variable table:A->nat->option R.Task.
Inductive Capture:A->list nat->Logs->A->Prop:=
 |done:forall s,Capture s [] empty s
 |more:forall s actor mid actors rest out,
   step s actor mid -> Capture mid actors rest out ->
   Capture s (actor::actors) (plus (record (table s) (table mid)) rest) out.
End Capture.
Arguments Capture {A} step table _ _ _ _.

Lemma chain n a b c first last :
 Aligned n a first b -> Aligned n b last c -> Aligned n a (plus first last) c.
Proof. intros Earlier Later observer. exact (join _ _ _ _ _ _ (Earlier observer) (Later observer)). Qed.

Lemma stutter n table : Aligned n table (record table table) table.
Proof. intro observer. apply unchanged. Qed.

Definition old s observer := option_map R.embedded_task (W.workers s observer).

Lemma changed n s actor birth before after runtime :
 W.workers s actor=Some (W.task birth before) ->
 runs n (legacy n before) (old_events before after) (legacy n after) ->
 let out:=W.updated s actor (W.task birth after) runtime in
 Aligned n (old s) (record (old s) (old out)) (old out).
Proof.
 intros At Path out observer. unfold record,old,out.
 cbn [W.updated W.workers]. destruct (Nat.eq_dec observer actor) as [->|Different].
 - rewrite W.put_same,At. exact (conj eq_refl Path).
 - rewrite W.put_other by exact Different. apply unchanged.
Qed.

Local Ltac one := eapply WT.more;[reflexivity|apply WT.done].

Section Claim.
Variables (ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs sharedId:nat)(noMark:bool).
Local Notation n := (length ds).
Local Notation primitive := (W.Step ds hash base gate jobs sharedId noMark).

Lemma old_step s actor out:primitive s actor out -> Allocation.Future s ->
 Aligned n (old s) (record (old s) (old out)) (old out).
Proof.
 intro Run. destruct Run;intro Before.
 1,3: apply stutter.
 1: {
  intro observer. unfold record,old. cbn [W.workers].
  destruct (Nat.eq_dec observer (S lane)) as [->|Different].
  - rewrite W.put_same. unfold Allocation.Future in Before. rewrite H in Before.
    rewrite (Before lane (Nat.le_refl lane)). apply WT.done.
  - rewrite W.put_other by exact Different. apply unchanged.
 }
 all: eapply changed;[exact H|].
 all: try solve [apply WT.done | one | destruct answer;one].
 - eapply WT.more;[|apply WT.done].
   exact (WC.ready_step T n timing (N.mkState low high N.Cursor) N.SelectLocal
     (N.selected n low (Datatypes.S low) high) (N.local n low high H0)).
 - assert (Test:(low<?high)=false) by (apply Nat.ltb_ge;exact H0).
   eapply WT.more;[|apply WT.done].
   refine (WC.ready_step T n timing (N.mkState low high N.Cursor) N.StartClaim
     (N.mkState low high N.Claim) _).
   cbn [N.advance N.phase N.lo N.hi]. rewrite Test. reflexivity.
 - assert (Test:(key<?n)=true) by (apply Nat.ltb_lt;exact H0).
   cbn [legacy]. unfold N.selected. rewrite Test. apply WT.done.
 - assert (Test:(key<?n)=false) by (apply Nat.ltb_ge;exact H0).
   cbn [legacy]. unfold N.selected. rewrite Test. apply WT.done.
Qed.

Theorem old_trace s actors out :
 W.Runs ds hash base gate jobs sharedId noMark s actors out -> Allocation.Future s ->
 exists log, Capture primitive old s actors log out /\ Aligned n (old s) log (old out).
Proof.
 intro Run;induction Run as [s|s actor mid actors out First Rest IH];intro Before.
 - exists empty. split;[constructor|intro observer;apply same].
 - destruct (IH (Allocation.future_step ds hash base gate jobs sharedId noMark
    s actor mid First Before)) as [log [Trace Valid]].
   exists (plus (record (old s) (old mid)) log). split.
   + econstructor;[exact First|exact Trace].
   + eapply chain;[exact (old_step _ _ _ First Before)|exact Valid].
Qed.
End Claim.

Lemma updated n s actor birth before after runtime :
 R.tasks s actor=Some (R.task birth before) ->
 runs n (control n before) (events before after) (control n after) ->
 let out:=R.updated s actor (R.task birth after) runtime in
 Aligned n (R.tasks s) (record (R.tasks s) (R.tasks out)) (R.tasks out).
Proof.
 intros At Path out observer. unfold record,out.
 destruct (Nat.eq_dec observer actor) as [->|Different].
 - rewrite R.updated_same,At. exact (conj eq_refl Path).
 - rewrite R.updated_other by exact Different. apply unchanged.
Qed.

Lemma refined_step n s actor out : R.Step s actor out ->
 Aligned n (R.tasks s) (record (R.tasks s) (R.tasks out)) (R.tasks out).
Proof.
 intro Run;destruct Run.
 5,10: apply stutter.
 all: eapply updated;[exact H|].
 all: try solve [apply WT.done | one | destruct answer;one | destruct pc;apply WT.done].
 - eapply WT.more;[reflexivity|one].
 - destruct value;[exfalso;apply H0;reflexivity|one].
Qed.

Theorem refined_trace n s actors out : R.Runs s actors out ->
 exists log, Capture R.Step R.tasks s actors log out /\ Aligned n (R.tasks s) log (R.tasks out).
Proof.
 intro Run;induction Run as [s|s actor mid actors out First Rest IH].
 - exists empty. split;[constructor|intro observer;apply same].
 - destruct IH as [log [Trace Valid]].
   exists (plus (record (R.tasks s) (R.tasks mid)) log). split.
   + econstructor;[exact First|exact Trace].
   + eapply chain;[exact (refined_step n _ _ _ First)|exact Valid].
Qed.

Lemma wake n t:Link n t (observe t (option_map NT.wake_task t)) (option_map NT.wake_task t).
Proof.
 destruct t as [[birth [pc|timing low high pc]]|].
 - apply unchanged.
 - destruct pc;try solve [apply unchanged]. split;[reflexivity|one].
 - apply unchanged.
Qed.

Lemma stop_step n s actor out : SS.Step s actor out ->
 Aligned n (SS.tasks s) (record (SS.tasks s) (SS.tasks out)) (SS.tasks out).
Proof.
 intro Run;destruct Run;try solve [apply stutter].
 - intro observer. apply wake.
 - exact (refined_step n _ _ _ H0).
Qed.

Theorem stop_trace n s actors out : SS.Runs s actors out ->
 exists log, Capture SS.Step SS.tasks s actors log out /\ Aligned n (SS.tasks s) log (SS.tasks out).
Proof.
 intro Run;induction Run as [s|s actor mid actors out First Rest IH].
 - exists empty. split;[constructor|intro observer;apply same].
 - destruct IH as [log [Trace Valid]].
   exists (plus (record (SS.tasks s) (SS.tasks mid)) log). split.
   + econstructor;[exact First|exact Trace].
   + eapply chain;[exact (stop_step n _ _ _ First)|exact Valid].
Qed.
End SourceParallelWorkerControlProjection.
Print Assumptions SourceParallelWorkerControlProjection.old_trace
 SourceParallelWorkerControlProjection.refined_trace SourceParallelWorkerControlProjection.stop_trace.
