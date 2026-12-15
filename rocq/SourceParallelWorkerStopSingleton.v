(** One declaration, quiet diagnostics, Main-only allocation prefix.
    Main acquires the packet for key zero through the actual Get. The
    ordered loop consumes that packet, registers the deferred report
    and runs stopWorkers. The mixed program and worker suffix share the
    same output runtime. Both accepted and rejected verdicts agree with
    the serial fold. A misprediction remains a separate public failure.

    The worker noMark choice only describes the spawned bodies. This is a
    finite source execution with the marking-free self installer.
    Mapping internal scheduler transitions to worker program counters,
    marked execution, fairness and native identity remain open. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax CachedInstallDriver SourceDeferredBase SourceIndex
 SourceParallelWorkerStopFirstGet SourceParallelWorkerStopReachable
 SourceParallelWorkerStopAcquired SourceParallelWorkerStopCleanup
 SourceParallelWorkerStopSuffix SourceParallelRefinedNotificationTransport
 SourceParallelCallerMachine SourceParallelWorkerClaimMachine
 SourceParallelInstallSpawnPrefix SourceParallelInstallTaskOrigins
 SourceParallelTaskEffects SourceParallelTaskRegistration SourceParallelTaskReport
 SourceParallelRuntimeControlledGet SourceParallelRuntimeControlledLoop
 SourceParallelRuntimeControlledHeartbeat SourceParallelRuntimeControlledStopSync
 SourceParallelRuntimeCleanupTrace SourceParallelRuntimeMachine
 SourceParallelPostCommitProgram SourceParallelPostCommitControl SourceParallelPostCommitIO
 SourcePromiseReportedProgram SourcePromiseFineHistory SourcePublishedSlots
 SourcePublishedCommit SourcePredictionLookup SourceConstructedParallel
 SourceDiagnosticInstallPacket SourceDiagnosticPromiseView SourceDiagnosticPacketCommit
 SourceDiagnosticParallelCommit SourceDiagnosticParallelExact SourceDiagnosticInstallFold
 SourceDiagnosticComplete SourceDiagnosticFailure SourceDriverDiagnostic SourcePins
 SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefSwapCall SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelWorkerStopSingleton.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.

Definition empty_report : SourceParallelTaskRegistration.Report :=
 SourceParallelTaskEffects.Return None.
Definition report := @P.initial SourceParallelTaskRegistration.Report unit empty_report.
Definition calls (packet:SourceDiagnosticInstallPacket.Packet) := [(0,Some packet)].

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool) (times:SourceParallelPostCommitIO.Times) (tStart tEnd tE tF:nat).
Local Notation ds := (d::[]).
Local Notation programs := SourceParallelWorkerStopReachable.idle_programs.
Local Notation handles := (seq 0 jobs).
Local Notation initial := (W.initial ds hash base gate jobs 0 programs).
Local Notation start := (C.initial W.Value ds hash base gate jobs 0 programs).
Local Notation vis := (SourcePublishedCommit.counters ds hash parts).
Local Notation program := (SourcePromiseReportedProgram.run mode fuel pins vis ds).
Local Notation t0 := (SourceParallelPostCommitIO.t0 times).
Local Notation acquired := (SourceParallelRuntimeControlledGet.Executed mode fuel pins
 ds hash parts base gate jobs 0 0 start).
Local Notation loop := (SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts
 base gate jobs 0 0 1 t0).
Local Notation steps := (SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts
 base gate jobs 0 sharedId noMark).
Local Notation reached := (SourceParallelWorkerStopAcquired.Reached mode fuel pins ds hash
 parts base gate jobs sharedId noMark).
Local Notation whole := (SourceParallelPostCommitProgram.whole times gate jobs 0
 tStart handles program).
Local Notation post := (SourceParallelPostCommitProgram.Run mode fuel pins ds hash parts
 base gate jobs 0 0 1 t0 whole start report).
Local Notation control := (SourceParallelPostCommitControl.Run mode fuel pins ds hash parts
 base gate jobs 0 0 1 times tStart handles program start report).
Local Notation serial_result := (SourceDiagnosticInstallFold.install
 (SourceDiagnosticComplete.step mode fuel pins) ds CachedInstallDriver.initial).

Definition outcome packet := SourceDiagnosticPacketCommit.run mode fuel pins ds vis [Some packet].

(** The loop starts at position zero. Its heartbeat is silent at stride
    zero, but its first counter comparison and acquisition still run. *)
Lemma consume counters committed packet :
 nth_error counters 0=Some 0 ->
 acquired committed (Some packet) ->
 loop (SourcePromiseReportedProgram.run mode fuel pins counters ds)
   start [] committed (calls packet)
   (Normal (SourceDiagnosticPacketCommit.run mode fuel pins ds counters [Some packet])).
Proof.
 intros Counter Get.
 unfold SourcePromiseReportedProgram.run,SourceDiagnosticPacketCommit.run,calls.
 cbn [SourcePromiseReportedProgram.loop SourceDiagnosticPacketCommit.loop].
 rewrite Counter.
 eapply SourceParallelRuntimeControlledLoop.reported with
   (prefix:=[]) (mid:=start) (suffix:=[]).
 - split; [reflexivity|split;reflexivity].
 - eapply SourceParallelRuntimeControlledLoop.acquired with (mid:=committed).
   + exact Get.
   + destruct packet as [[key answer] good].
     destruct key as [|key]; cbn [nth_error Nat.eqb];
       [|apply SourceParallelRuntimeControlledLoop.returned].
     destruct good.
     * destruct answer as [error|[[constants tables] group]];
         apply SourceParallelRuntimeControlledLoop.returned.
     * destruct (SourcePins.andPinOk d); [apply SourceParallelRuntimeControlledLoop.returned|].
       destruct (SourceDiagnosticInstallFold.declStep (SourceDiagnosticComplete.step mode fuel pins)
         (CachedInstallDriver.mkAccumulator 0 (SourceIndex.make Env_empty) []) d);
         apply SourceParallelRuntimeControlledLoop.returned.
Qed.

Lemma packet_result committed packet :
 0<parts -> acquired committed (Some packet) ->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts (slots committed) 0 /\
 forall verdict, outcome packet=SourceDiagnosticParallelCommit.Verdict verdict ->
   serial_result=verdict.
Proof.
 intros Positive Get.
 pose proof (SourceParallelRuntimeControlledGet.packet_exact mode fuel pins ds hash parts
   base gate jobs 0 0 0 programs [start] start committed packet Positive
   ltac:(repeat constructor) ltac:(constructor) Get) as Delivered.
 change (packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts (slots committed) 0)
   in Delivered.
 split; [exact Delivered|].
 assert (Exact : outcome packet=SourceDiagnosticParallelCommit.run mode fuel pins ds hash
   (SourcePredictionLookup.actual ds hash parts)
   (SourceDiagnosticPromiseView.snapshot (slots committed)) vis (SourceConstructedParallel.replies ds)).
 { unfold outcome. apply SourceDiagnosticPacketCommit.exact.
   intros [|key] Inside.
   - change (Some (Some packet)=Some (Some
       (SourcePromiseFineHistory.expected mode fuel pins ds hash parts (slots committed) 0))).
     rewrite Delivered. reflexivity.
   - cbn [length] in Inside. lia. }
 intros verdict Verdict. rewrite Exact in Verdict.
 exact (SourceDiagnosticParallelExact.actual mode fuel pins ds hash parts
   (SourceDiagnosticPromiseView.snapshot (slots committed)) vis
   (SourceConstructedParallel.replies ds) verdict Verdict).
Qed.

Definition Classified result out :=
 match result with
 | SourceDiagnosticParallelCommit.Verdict (inr installed) =>
     serial_result=inr installed /\ SourceDiagnosticParallelCommit.public result=inr installed
 | SourceDiagnosticParallelCommit.Verdict (inl error) =>
     serial_result=inl error /\
     SourceDiagnosticParallelCommit.public result=inl
       (SourceDiagnosticFailure.source error,SourceDiagnosticFailure.position error) /\
     Readable out
 | SourceDiagnosticParallelCommit.Mispredicted key position reason =>
     SourceDiagnosticParallelCommit.public result=inl
       (SourceDiagnosticParallelCommit.mismatch key position reason) /\ Readable out
 end.

Definition Registered old :=
 exists prefix written,
 steps (SourceParallelWorkerStopReachable.projected initial) prefix
   (SourceParallelInstallSpawnPrefix.atEntry
     (SourceParallelInstallSpawnPrefix.entry tStart handles start (W.origins old) written)) /\
 P.cell written=Some (SourceParallelTaskReport.drain handles) /\
 W.origins old=SourceParallelInstallTaskOrigins.ordered sharedId noMark 0 handles.

Lemma finish old prefix committed result out :
 steps (SourceParallelWorkerStopReachable.projected initial) prefix
   (SourceParallelWorkerStopReachable.projected old) ->
 W.common old=start ->
 reached old tStart handles committed (SourceParallelPostCommitControl.resolveAll result)
   SS.NormalStop out ->
 (forall verdict, result=SourceDiagnosticParallelCommit.Verdict verdict ->
   serial_result=verdict) ->
 Registered old /\ CT.stopped W.Value out /\ Classified result out.
Proof.
 intros Prefix Before (ticks & written & Drain & Worker) Verdict.
 set (e:=SourceParallelInstallSpawnPrefix.entry tStart handles start (W.origins old) written).
 assert (Calls : steps (SourceParallelWorkerStopReachable.projected initial)
   (prefix ++ [SourceParallelInstallSpawnPrefix.DrainStored handles ticks;
               SourceParallelInstallSpawnPrefix.CountersAllocated])
   (SourceParallelInstallSpawnPrefix.atEntry e)).
 { eapply SourceParallelWorkerStopReachable.append; [exact Prefix|].
   unfold SourceParallelWorkerStopReachable.projected. rewrite Before in Drain |- *. exact Drain. }
 destruct (SourceParallelInstallSpawnPrefix.ready mode fuel pins ds hash parts base gate
   jobs 0 sharedId noMark start [] (W.drainRef initial) _ e ltac:(constructor) Calls)
   as [Origins [_ [_ [Cell _]]]].
 split.
 - eexists. exists written. exact (conj Calls (conj Cell Origins)).
 - destruct Worker as (actors & mid & Bound & Run & Site & Tag & Sync & Walk & Safe & Keep & Full).
   split.
   + exact (CT.remains_stopped W.Value _ _ (proj1 Safe)
       (proj1 (SourceParallelRuntimeControlledStopSync.stopped W.Value 0 _ _ Sync))).
   + destruct result as [[error|installed]|key position reason].
     * split; [exact (Verdict _ eq_refl)|split; [reflexivity|exact (Full eq_refl)]].
     * split; [exact (Verdict _ eq_refl)|reflexivity].
     * split; [reflexivity|exact (Full eq_refl)].
Qed.

Definition events result ticks :=
 [SourceParallelPostCommitProgram.External [];
  SourceParallelPostCommitProgram.External [Response MonoNanos (inr tEnd)];
  SourceParallelPostCommitProgram.External [Response MonoMs (inr tE)];
  SourceParallelPostCommitProgram.ReportStored
    (SourceParallelTaskReport.report jobs tStart tEnd handles) ticks;
  SourceParallelPostCommitProgram.WorkersStopped
    (SourceParallelPostCommitControl.resolveAll result);
  SourceParallelPostCommitProgram.External [Response MonoMs (inr tF)]].

Theorem singleton (Positive:0<parts) :
 exists old committed packet ticks written previous out,
 W.Runs ds hash base gate jobs sharedId noMark initial
   (repeat 0 (Datatypes.S (Datatypes.S jobs))) old /\
 W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart handles /\
 Registered old /\
 acquired committed (Some packet) /\
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts (slots committed) 0 /\
 loop program start [] committed (calls packet) (Normal (outcome packet)) /\
 SourceParallelTaskRegistration.setReport 0 jobs tStart tEnd handles report ticks written previous /\
 P.cell written=Some (SourceParallelTaskReport.report jobs tStart tEnd handles) /\
 reached old tStart handles committed (SourceParallelPostCommitControl.resolveAll (outcome packet))
   SS.NormalStop out /\
 post (events (outcome packet) ticks) out written (calls packet)
   (Normal (SourceDiagnosticParallelCommit.public (outcome packet))) /\
 control [Response MonoNanos (inr tEnd);Response MonoMs (inr tE);Response MonoMs (inr tF)]
   out written (calls packet) (Normal (SourceDiagnosticParallelCommit.public (outcome packet))) /\
 CT.stopped W.Value out /\ Classified (outcome packet) out.
Proof.
 destruct (SourceParallelWorkerStopReachable.allocation mode fuel pins ds hash parts base gate
   jobs sharedId noMark tStart 0 programs) as (old & prefix & Claims & Prefix & Phase & Before).
 change (W.common old=start) in Before.
 destruct (SourceParallelWorkerStopFirstGet.installed mode fuel pins d [] hash parts base gate jobs
   Positive) as (committed & packet & Get & Free).
 pose proof (SourcePublishedSlots.counter [] d [] hash parts Positive) as Counter.
 change (nth_error vis 0=Some 0) in Counter.
 pose proof (consume vis committed packet Counter Get) as Loop.
 destruct (packet_result committed packet Positive Get) as [Delivered Verdict].
 assert (Entry : SourceParallelInstallSpawnPrefix.countersNew (W.common old)=start).
 { rewrite Before. reflexivity. }
 pose proof Loop as Run. rewrite <-Entry in Run.
 destruct (SourceParallelWorkerStopAcquired.normal_quiet mode fuel pins ds hash parts
   base gate jobs sharedId noMark 0 1 times programs _ old tStart handles Claims Phase
   [] committed (calls packet) (outcome packet) report empty_report tEnd tE tF
   eq_refl Run Free ltac:(apply P.initial_good) ltac:(left;reflexivity))
   as (ticks & written & previous & out & Stored & Worker & Post).
 rewrite Entry in Post.
 destruct (finish old prefix committed (outcome packet) out Prefix Before Worker Verdict)
   as [Ready [Stopped Cases]].
 exists old,committed,packet,ticks,written,previous,out.
 split; [exact Claims|split; [exact Phase|split; [exact Ready|]]].
 split; [exact Get|split; [exact Delivered|split; [exact Loop|]]].
 split; [exact Stored|split].
 - destruct Stored as (mid & Invoke & Ticks & Cell & Reply). exact Cell.
 - split; [exact Worker|split; [exact Post|split; [|exact (conj Stopped Cases)]]].
   destruct Ready as [prior [drain [Actual _]]].
   exact (proj1 (SourceParallelInstallSpawnPrefix.postcommit_from_entry mode fuel pins ds hash
     parts base gate jobs 0 sharedId noMark start [] (W.drainRef initial) prior
     (SourceParallelInstallSpawnPrefix.entry tStart handles start (W.origins old) drain)
     times 0 1 program report (events (outcome packet) ticks) out written (calls packet)
     (Normal (SourceDiagnosticParallelCommit.public (outcome packet)))
     ltac:(constructor) Actual Post)).
Qed.
End Program.
End SourceParallelWorkerStopSingleton.
Print Assumptions SourceParallelWorkerStopSingleton.consume.
Print Assumptions SourceParallelWorkerStopSingleton.packet_result.
Print Assumptions SourceParallelWorkerStopSingleton.singleton.
