(** A concrete Main-first schedule through the full ordered loop with
    disabled diagnostics. Each reached acquisition is a successful
    SelfInstall. Prediction failure, a checking failure, and an empty
    input all take the literal branches of the program. Packet agreement
    is required only at indices the program visits. The expected packet
    vector below is used to interpret this execution, never to produce
    a reply. It includes indices after an early exit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceIOEffects
 SourceParallelWorkerStopNextGet SourceParallelWorkerStopReachable
 SourceParallelWorkerStopAcquired SourceParallelWorkerStopCleanup
 SourceParallelRefinedNotificationTransport SourceParallelCallerMachine
 SourceParallelWorkerClaimMachine SourceParallelInstallBody
 SourceParallelRuntimeControlledLoop SourceParallelRuntimeControlledGet
 SourceParallelRuntimeControlledHeartbeat SourcePromiseReportedProgram
 SourcePromiseCallerScheduler SourcePromiseClaimAcquired SourcePromiseFineHistory
 SourcePublishedCommit SourcePredictionLookup SourceConstructedParallel
 SourceDiagnosticPromiseView SourceDiagnosticInstallPacket SourceDiagnosticPacketCommit
 SourceDiagnosticParallelCommit SourceDiagnosticParallelExact SourceDiagnosticInstallFold
 SourceDiagnosticComplete SourcePins SourceIndex CachedInstallDriver.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelWorkerStopQuietLoop.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation caller := (C.caller W.Value).
Local Notation programs := SourceParallelWorkerStopReachable.idle_programs.
Local Notation free := SourceParallelWorkerStopAcquired.Uncontended.
Local Notation evaluate := SourcePromiseReportedProgram.evaluate.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs total t0:nat).
Local Notation history := (PS.Runs mode fuel pins ds hash parts base gate jobs).
Local Notation start := (C.initial W.Value ds hash base gate jobs 0 programs).
Local Notation ready := (SourceParallelWorkerStopNextGet.Ready mode fuel pins ds hash parts
 base gate jobs).
Local Notation run := (SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash
 parts base gate jobs 0 0 total t0).
Local Notation expected := (SourcePromiseFineHistory.expected mode fuel pins ds hash parts).
Local Notation vis := (SourcePublishedCommit.counters ds hash parts).
Local Notation program := (SourcePromiseReportedProgram.run mode fuel pins vis ds).
Local Notation loop := (SourcePromiseReportedProgram.loop mode fuel pins vis).

Definition packets final :=
 map (fun index => Some (expected (slots final) index)) (seq 0 (length ds)).
Definition Delivered final (entry:nat*option Body.Packet) :=
 fst entry<length ds /\ snd entry=Some (expected (slots final) (fst entry)).
Definition Finished code before :=
 exists final calls result,
 run code before [] final calls (Normal result) /\
 free final /\ history (caller before) (caller final) /\
 Forall (Delivered final) calls /\ result=evaluate (packets final) code.

Lemma packet_at final key : key<length ds ->
 nth_error (packets final) key=Some (Some (expected (slots final) key)).
Proof.
 intro Inside. unfold packets. rewrite nth_error_map,
   (SourcePredictionLookup.sequence_at (length ds) 0 key Inside). reflexivity.
Qed.

Lemma returned key before result : ready key before ->
 Finished (SourcePromiseReportedProgram.Return result) before.
Proof.
 intro Ready. exists before,[],result. split; [constructor|split].
 - exact (SourceParallelWorkerStopNextGet.uncontended mode fuel pins ds hash parts base gate
     jobs key before Ready).
 - split; [constructor|split; [constructor|reflexivity]].
Qed.

Lemma report position d code before : Finished code before ->
 Finished (SourcePromiseReportedProgram.Report position d code) before.
Proof.
 intros (final & calls & result & Run & Rest).
 exists final,calls,result. split; [|exact Rest].
 eapply SourceParallelRuntimeControlledLoop.reported with
   (prefix:=[]) (mid:=before) (suffix:=[]); [|exact Run].
 split; [reflexivity|split;reflexivity].
Qed.

Lemma acquire key (next:option Body.Packet->SourcePromiseReportedProgram.Program) before :
 0<parts -> key<length ds -> ready key before ->
 (forall mid packet, ready (Datatypes.S key) mid -> Finished (next (Some packet)) mid) ->
 Finished (SourcePromiseReportedProgram.Acquire key next) before.
Proof.
 intros Positive Inside Ready Continue.
 destruct (SourceParallelWorkerStopNextGet.next_get mode fuel pins ds hash parts base gate
   jobs key before Positive Inside Ready)
   as (mid & packet & Get & Mid & First & Meaning).
 destruct (Continue mid packet Mid)
   as (final & calls & result & Run & Free & Later & Replies & Result).
 assert (Exact : packet=expected (slots final) key) by exact (Meaning (caller final) Later).
 exists final,((key,Some packet)::calls),result. split.
 - eapply SourceParallelRuntimeControlledLoop.acquired; [exact Get|exact Run].
 - split; [exact Free|split].
   + eapply SourcePromiseClaimAcquired.append; [exact First|exact Later].
   + split.
     * constructor; [split; [exact Inside|cbn [fst snd]; rewrite Exact;reflexivity]|exact Replies].
     * cbn [SourcePromiseReportedProgram.evaluate]. rewrite (packet_at final key Inside),<-Exact.
       exact Result.
Qed.

Lemma execute rest :
 0<parts -> forall key position count environment pending before,
 key+length rest<=length ds -> ready key before ->
 Finished (loop rest key position count environment pending) before.
Proof.
 intro Positive. induction rest as [|d rest IH]; intros key position count env pend before Bound Ready.
 - apply (returned key). exact Ready.
 - cbn [SourcePromiseReportedProgram.loop]. apply report.
   destruct (nth_error vis key) as [v|]; [|apply (returned key);exact Ready].
   destruct (v=?count); [|apply (returned key);exact Ready].
   assert (Inside : key<length ds) by (cbn [length] in Bound;lia).
   apply acquire; [exact Positive|exact Inside|exact Ready|].
   intros mid [[index answer] good] Mid.
   destruct (index=?key); [|apply (returned (Datatypes.S key));exact Mid].
   destruct good.
   + destruct answer as [error|[[constants tables] group]].
     * apply (returned (Datatypes.S key)). exact Mid.
     * apply IH; [cbn [length] in Bound;lia|exact Mid].
   + destruct (SourcePins.andPinOk d); [apply (returned (Datatypes.S key));exact Mid|].
     destruct (SourceDiagnosticInstallFold.declStep (SourceDiagnosticComplete.step mode fuel pins)
       (CachedInstallDriver.mkAccumulator position env pend) d);
       apply (returned (Datatypes.S key));exact Mid.
Qed.

Definition outcome final :=
 SourceDiagnosticParallelCommit.run mode fuel pins ds hash
   (SourcePredictionLookup.actual ds hash parts) (SourceDiagnosticPromiseView.snapshot (slots final))
   vis (SourceConstructedParallel.replies ds).

Theorem executed :
 0<parts -> exists final calls,
 run program start [] final calls (Normal (outcome final)) /\
 free final /\ Forall (Delivered final) calls /\
 forall verdict, outcome final=SourceDiagnosticParallelCommit.Verdict verdict ->
 SourceDiagnosticInstallFold.install (SourceDiagnosticComplete.step mode fuel pins) ds
   CachedInstallDriver.initial=verdict.
Proof.
 intro Positive.
 destruct (execute ds Positive 0 0 0 (SourceIndex.make Env_empty) [] start
   (Nat.le_refl _) (SourceParallelWorkerStopNextGet.initial mode fuel pins ds hash parts base
     gate jobs))
   as (final & calls & result & Run & Free & History & Replies & Result).
 assert (Exact : result=outcome final).
 { rewrite Result,SourcePromiseReportedProgram.exact.
   change (SourceDiagnosticPacketCommit.run mode fuel pins ds vis (packets final)=outcome final).
   unfold outcome. apply SourceDiagnosticPacketCommit.exact.
   intros key Inside. exact (packet_at final key Inside). }
 exists final,calls. split; [rewrite <-Exact;exact Run|].
 split; [exact Free|split; [exact Replies|]].
 intros verdict Verdict. exact (SourceDiagnosticParallelExact.actual mode fuel pins ds hash parts
   (SourceDiagnosticPromiseView.snapshot (slots final)) vis (SourceConstructedParallel.replies ds)
   verdict Verdict).
Qed.
End Program.
End SourceParallelWorkerStopQuietLoop.
Print Assumptions SourceParallelWorkerStopQuietLoop.executed.
