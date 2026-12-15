(** A reusable acquisition boundary for the quiet commit helper.
    The private self statistics and counters need not be initial after
    the first acquisition. They remain callable after each update. The
    selected publication computes the packet also for every later
    extension of that same caller history. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats
 SourceParallelWorkerStopNextClaim SourceParallelWorkerStopNextInstall
 SourceParallelWorkerStopAcquired SourceParallelWorkerStopReachable
 SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup
 SourceParallelWorkerClaimMachine SourceParallelCallerMachine SourceParallelInstallBody
 SourceParallelInstallTiming SourceParallelRuntimeMixedLive SourceParallelRuntimeTimedLive
 SourceParallelRuntimeControlledInstall SourceParallelRuntimeControlledLive
 SourceParallelRuntimeControlledGet SourceParallelRuntimeControlledAcquire
 SourceParallelRuntimeControlledTiming SourceParallelRuntimeControlledSelfTiming
 SourceParallelRuntimeControlledCommit SourceParallelRuntimeControlledDefer
 SourceParallelRuntimeCounterControl SourceParallelRuntimeSelfControl
 SourceParallelRuntimeReferences SourceParallelRuntimeSelfTiming
 SourcePromiseCallerScheduler SourcePromiseAcquirePrelude SourcePromiseFineSchedulerExecution
 SourcePromiseInstallerControlled SourcePromiseCallerControlledDefer
 SourcePromiseRecordCall SourcePromiseFineHistory SourcePromiseClaimAcquired
 SourceTypedRefProtocol SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopNextGet.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation caller := (C.caller W.Value).
Local Notation scheduled := (C.scheduled W.Value).
Local Notation self := (C.self W.Value).
Local Notation counters := (C.counters W.Value).
Local Notation enabled := SourceParallelRuntimeTimedLive.enabled.
Local Notation selected := SourcePromiseAcquirePrelude.SelfInstall.
Local Notation programs := SourceParallelWorkerStopReachable.idle_programs.
Local Notation promises := (fun s => Body.promises (Fine.body (PS.shared s))).

Definition Stats s :=
 (exists old, P.Good old (self s)) /\
 SourceTypedRefGetCall.Available SourceStats.WStats unit 0 (self s).
Definition Counts s :=
 (exists old, P.Good old (counters s)) /\
 SourceTypedRefGetCall.Available (list nat) unit 0 (counters s).
Definition Quiet s := enabled s=false /\ Stats s /\ Counts s.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs:nat).
Local Notation history := (PS.Runs mode fuel pins ds hash parts base gate jobs).
Local Notation prepared := (SourceParallelWorkerStopNextClaim.Prepared mode fuel pins ds
 hash parts base gate jobs).
Local Notation start := (C.initial W.Value ds hash base gate jobs 0 programs).
Local Notation expected := (SourcePromiseFineHistory.expected mode fuel pins ds hash parts).

Definition Ready key s := prepared key (caller s) /\ Quiet s.

Theorem initial : Ready 0 start.
Proof.
 split; [apply SourceParallelWorkerStopNextClaim.initialized|].
 split; [reflexivity|split].
 - split; [exists SourceStats.empty;apply P.initial_good|left;reflexivity].
 - split; [exists (repeat 0 4);apply P.initial_good|left;reflexivity].
Qed.

Lemma uncontended key s : Ready key s -> SourceParallelWorkerStopAcquired.Uncontended s.
Proof.
 intros [[_ [_ [_ [Resources _]]]] _].
 apply SourceParallelWorkerStopReachable.installer_ready. exact Resources.
Qed.

Section Index.
Variable key : nat.
Local Notation install := (SourcePromiseInstallerControlled.Executed mode fuel pins ds hash
 parts base gate jobs 0 key).
Local Notation defer := (SourcePromiseCallerControlledDefer.Call ds hash base gate jobs 0).
Local Notation acquire := (SourceParallelRuntimeControlledAcquire.Call W.Value mode fuel
 pins ds hash parts base gate jobs 0 key).
Local Notation timed := (SourceParallelRuntimeControlledSelfTiming.Executed mode fuel pins
 ds hash parts base gate jobs 0 key).
Local Notation commit := (SourceParallelRuntimeControlledCommit.Executed mode fuel pins
 ds hash parts base gate jobs 0 key).

Lemma timed_install before out packet next (tBegin tEnd:nat) :
 Quiet before -> install (caller before) out packet next ->
 exists stored,
 timed before stored packet next /\ caller stored=out /\
 enabled stored=false /\ Stats stored /\ counters stored=counters before.
Proof.
 intros [Disabled [[[old Valid] Available] CountsBefore]] BodyRun.
 destruct (SourceParallelRuntimeSelfControl.read_complete W.Value 0 before old Valid Available)
   as (readout & timing & Read & Readable & previous & Good).
 assert (Before : caller readout=caller before).
 { exact (SourceParallelRuntimeSelfControl.read_caller W.Value 0 _ _ _ Read). }
 assert (Off : enabled readout=false).
 { destruct Read as [_ Frame]. rewrite Frame. exact Disabled. }
 set (after:=scheduled readout out).
 set (updated:=SourceStats.add timing key tBegin tEnd).
 destruct (SourceParallelRuntimeSelfControl.write_complete W.Value 0 after updated previous
   Good Readable) as (stored & Write & Writable & Updated).
 assert (After : caller stored=out).
 { exact (SourceParallelRuntimeSelfControl.write_caller W.Value 0 _ _ _ Write). }
 exists stored. split.
 - exists readout,after,timing,updated. split; [exact Read|split; [|exact Write]].
   exists tBegin,tEnd,readout,after. split; [apply SourceParallelInstallTiming.clock_reply|].
   split; [rewrite Off;reflexivity|split].
   + split; [|reflexivity]. change (install (caller readout) out packet next).
     rewrite Before. exact BodyRun.
   + split; [apply SourceParallelInstallTiming.clock_reply|split].
     * rewrite Off. reflexivity.
     * reflexivity.
 - split; [exact After|].
   destruct Read as [_ ReadFrame], Write as [_ WriteFrame].
   split; [rewrite WriteFrame;exact Off|split].
   + split; [exists updated;exact Updated|exact Writable].
   + rewrite WriteFrame. change (counters readout=counters before).
     rewrite ReadFrame. reflexivity.
Qed.

Lemma timed_commit before out final packet next (t0 tBegin tEnd t1:nat) :
 Quiet before -> install (caller before) out packet next -> defer out final next ->
 exists after, commit before after packet /\ caller after=final /\ Quiet after.
Proof.
 intros State Install Defer.
 destruct (timed_install before out packet next tBegin tEnd State Install)
   as (stored & Timed & Stored & Off & StatsStored & Same).
 set (deferred:=scheduled stored final).
 assert (CountsHere : Counts deferred).
 { change (Counts stored). unfold Counts. rewrite Same. exact (proj2 (proj2 State)). }
 destruct CountsHere as [[old Valid] Available].
 destruct (SourceParallelRuntimeCounterControl.complete W.Value 0 t0 t1 deferred old
   Valid Available) as (after & actual & Counted & CountFree & Good).
 exists after. split.
 - exists stored,deferred,next,t0,t1,actual. split; [apply SourceParallelInstallTiming.clock_reply|].
   split; [exact Timed|split].
   + split; [|reflexivity]. change (defer (caller stored) final next).
     rewrite Stored. exact Defer.
   + split; [apply SourceParallelInstallTiming.clock_reply|exact Counted].
 - split; [exact (SourceParallelRuntimeCounterControl.caller W.Value 0 _ _ _ _ _ Counted)|].
   destruct Counted as [_ Frame].
   split; [rewrite Frame;exact Off|split].
   + rewrite Frame. exact StatsStored.
   + split; [eexists;exact Good|exact CountFree].
Qed.

(** Recover the actual take and its origin from the SelfInstall choice,
    allowing the packet proof to use the final promise array. *)
Lemma meaning before mid after packet :
 0<parts -> key<length ds -> Ready key before ->
 acquire before mid selected -> commit mid after packet ->
 history (caller before) (caller after) /\
 forall final, history (caller after) final -> packet=expected (promises final) key.
Proof.
 intros Positive Inside [[Prefix _] _] [Acquire Attached] Commit.
 pose proof (SourcePromiseAcquirePrelude.selected mode fuel pins ds hash parts base gate jobs
   0 key _ _ _ Acquire) as Selection.
 cbn [SourcePromiseAcquirePrelude.History SourcePromiseAcquirePrelude.control
   SourcePromiseAcquirePrelude.machine] in Selection.
 destruct Selection as (observed & Read & Take).
 set (origin:=scheduled before observed).
 assert (Origin : history (PS.initial ds hash base gate jobs) (caller origin)).
 { eapply SourcePromiseClaimAcquired.append; [exact Prefix|].
   exact (SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs
     0 key _ _ Read). }
 split.
 - destruct (SourceParallelWorkerStopAcquired.committed mode fuel pins ds hash parts base
     gate jobs key origin mid after packet Origin Take Commit) as [Last _].
   eapply SourcePromiseClaimAcquired.append; [|exact Last].
   exact (SourcePromiseAcquirePrelude.actual mode fuel pins ds hash parts base gate jobs
     0 key _ _ Acquire).
 - intros final Later. exact (SourceParallelRuntimeControlledCommit.packet_exact mode fuel
     pins ds hash parts base gate jobs 0 key origin mid after packet final Positive Inside
     Origin Take Commit Later).
Qed.

Theorem next_get before :
 0<parts -> key<length ds -> Ready key before ->
 exists after packet,
 SourceParallelRuntimeControlledGet.Executed mode fuel pins ds hash parts base gate jobs
   0 key before after (Some packet) /\
 Ready (Datatypes.S key) after /\ history (caller before) (caller after) /\
 forall final, history (caller after) final -> packet=expected (promises final) key.
Proof.
 intros Positive Inside Start.
 destruct (SourceParallelWorkerStopNextInstall.next_install mode fuel pins ds hash parts
   base gate jobs key before Positive Inside (proj1 Start))
   as (claimed & stored & deferred & packet & next & cell & Acquire & Install & Defer &
       At & Value & Others & Next).
 set (mid:=scheduled before claimed).
 destruct (timed_commit mid stored deferred packet next 0 0 0 0 (proj2 Start) Install Defer)
   as (after & Commit & Final & Usable).
 exists after,packet. split.
 - exists mid,selected. split; [exact Acquire|]. exists packet. exact (conj Commit eq_refl).
 - split; [split; [rewrite Final;exact Next|exact Usable]|].
   exact (meaning before mid after packet Positive Inside Start Acquire Commit).
Qed.
End Index.
End Program.
End SourceParallelWorkerStopNextGet.
Print Assumptions SourceParallelWorkerStopNextGet.initial.
Print Assumptions SourceParallelWorkerStopNextGet.next_get.
