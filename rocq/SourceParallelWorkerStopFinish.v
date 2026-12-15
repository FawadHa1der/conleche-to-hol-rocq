(** The first heartbeat fails before any declaration is consumed.
    This source schedule connects the actual diagnostic, clock replies
    and thrown error to the task drain and the successful-flush branch
    of Main. The IO projection below starts at parInstall's tStart
    clock. Mapping the complete CLI prelude and native worker tasks to
    these source steps are distinct obligations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Strings.String.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopCaller SourceParallelWorkerStopReachable
 SourceParallelWorkerStopAcquired SourceParallelWorkerStopStored
 SourceParallelInstallSpawnPrefix SourceParallelCallerMachine
 SourceParallelRuntimeControlledLoop SourceParallelRuntimeControlledReport
 SourceParallelRuntimeCleanupTrace SourceParallelInstallHeartbeat
 SourceParallelPostCommitProgram SourceParallelPostCommitIO
 SourcePromiseReportedProgram SourcePublishedCommit
 SourceSerialHeartbeat SourceProcessEffects SourceProcessRun SourceProcessMain
 SourceIOEffects SourceIOControl SourceIORun SourceIOMain.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelWorkerStopFinish.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Module SP:=SourceParallelInstallSpawnPrefix.
Module SR:=SourceParallelWorkerStopReachable.
Module SA:=SourceParallelWorkerStopAcquired.
Module ST:=SourceParallelWorkerStopStored.
Module PE:=SourceProcessEffects.
Module PR:=SourceProcessRun.
Module IM:=SourceIOMain.
Module IR:=SourceIORun.

(** The diagnostic is best effort. Its own failed write is caught. *)
Definition diagnostic error (reply:PE.Reply) : PE.Trace :=
 [(PE.GetStderr,inr tt);
  (PE.WriteStderr (PR.lit ("con-leche: internal error: "%string)++error++[10]),reply)].

Lemma diagnostic_runs error reply :
 PE.Runs (PR.internal error) (diagnostic error reply) (PE.Normal 3).
Proof.
 destruct reply as [failure|[]];unfold PR.internal,PR.eprintln,diagnostic;
   cbn [PE.request PE.bind PE.catch];repeat constructor.
Qed.

Lemma typed_exit body before error reply :
 Runs body before (Fault error) ->
 Runs (IM.main body)
   (IM.trace (before++map embedEvent (diagnostic error reply)) (inr tt))
   (Halted 3).
Proof.
 intro Fails.
 assert (Caught:Runs (IR.run body)
   (IR.setupTrace++(before++map embedEvent (diagnostic error reply))) (Normal 3)).
 { unfold IR.run. eapply bind_normal with (value:=true).
   - apply embed_runs. exact PR.setup_succeeds.
   - eapply SourceIOControl.catch_fault;[exact Fails|].
     apply embed_runs. exact (diagnostic_runs error reply). }
 unfold IM.trace. rewrite (app_assoc IR.setupTrace
   (before++map embedEvent (diagnostic error reply)) (IM.suffix (inr tt))).
 exact (IM.run_exit body _ 3 (inr tt) Caught).
Qed.

(** External projection of the first heartbeat. The live snapshot
    comes from the controlled report below. Any subsequent IO program
    is unreachable under either failing reply. *)
Definition first_io d total t0 text (next:Program nat) : Program nat :=
 bind (request MonoNanos) (fun _=>
 bind (request MonoMs) (fun ms=>
 bind (request MonoNanos) (fun _=>
 bind (SourceSerialHeartbeat.writeFlush
   (SourceParallelInstallHeartbeat.line 0 total d ms t0 text)) (fun _=>next)))).

Lemma first_io_fails d total t0 text next (tStart ms ns:nat) flush error :
 Runs (first_io d total t0 text next)
   (Response MonoNanos (inr tStart)::SR.first_trace d total t0 ms ns flush error text)
   (Fault error).
Proof.
 unfold first_io,SR.first_trace.
 eapply bind_normal with (before:=[Response MonoNanos (inr tStart)])
   (value:=tStart) (after:=Response MonoMs (inr ms)::Response MonoNanos (inr ns)::
     SR.emitted flush (SourceParallelInstallHeartbeat.line 0 total d ms t0 text) error).
 - constructor;[exact I|constructor].
 - eapply bind_normal with (before:=[Response MonoMs (inr ms)]) (value:=ms)
     (after:=Response MonoNanos (inr ns)::
       SR.emitted flush (SourceParallelInstallHeartbeat.line 0 total d ms t0 text) error).
   + constructor;[exact I|constructor].
   + eapply bind_normal with (before:=[Response MonoNanos (inr ns)]) (value:=ns)
       (after:=SR.emitted flush (SourceParallelInstallHeartbeat.line 0 total d ms t0 text) error).
     * constructor;[exact I|constructor].
     * apply bind_fault. apply SR.fault_output.
Qed.

Section Fault.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (rest:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool) (tStart k total:nat) (times:SourceParallelPostCommitIO.Times)
 (ms ns:nat) (flush:bool) (error:Text).
Local Notation ds := (d::rest).
Local Notation stride := (Datatypes.S k).
Local Notation t0 := (SourceParallelPostCommitIO.t0 times).
Local Notation handles := (seq 0 jobs).
Local Notation initial := (W.initial ds hash base gate jobs stride SR.idle_programs).
Local Notation start := (C.initial W.Value ds hash base gate jobs stride SR.idle_programs).
Local Notation program := (SourcePromiseReportedProgram.run mode fuel pins
 (SourcePublishedCommit.counters ds hash parts) ds).
Local Notation events := (SR.first_trace d total t0 ms ns flush error).
Local Notation loop := (SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts
 base gate jobs 0 stride total t0 program start).
Local Notation whole := (SourceParallelPostCommitProgram.whole times gate jobs stride
 tStart handles program).
Local Notation post := (SourceParallelPostCommitProgram.Run mode fuel pins ds hash parts
 base gate jobs 0 stride total t0 whole start).

Theorem first_failure_exit :
 exists old failed text stopped,
 W.Runs ds hash base gate jobs sharedId noMark initial
   (repeat 0 (Datatypes.S (Datatypes.S jobs))) old /\
 W.mainPC old=SP.RegisterDrain tStart handles /\
 SourceParallelRuntimeControlledReport.Call 0 ns (SourceParallelInstallHeartbeat.label ds)
   start failed text /\
 loop (events text) failed [] (Fault error) /\
 (forall report,post report [SourceParallelPostCommitProgram.External (events text)]
    stopped report [] (Fault error)) /\
 CT.stopped W.Value stopped /\ Readable stopped /\
 ST.Joined mode fuel pins ds hash parts base gate jobs sharedId noMark stride SR.idle_programs
   old tStart failed stopped true SS.ExceptionalStop 3 /\
 forall next reply,
 Runs (IM.main (first_io d total t0 text next))
   (IM.trace ((Response MonoNanos (inr tStart)::events text)++
     map embedEvent (diagnostic error reply)) (inr tt)) (Halted 3).
Proof.
 destruct (SR.allocation mode fuel pins ds hash parts base gate jobs sharedId noMark tStart
   stride SR.idle_programs) as (old & prefix & Claims & Prefix & Phase & Before).
 change (W.common old=start) in Before.
 destruct (SR.heartbeat_fault mode fuel pins d rest hash parts base gate jobs
   k total times ms ns flush error) as (failed & text & Report & Loop & Free).
 assert (Entry:SP.countersNew (W.common old)=start) by (rewrite Before;reflexivity).
 pose proof Loop as Run. rewrite <-Entry in Run.
 destruct (SA.exceptional mode fuel pins ds hash parts base gate jobs sharedId noMark
   stride total times SR.idle_programs _ old tStart handles Claims Phase
   (events text) failed [] error Run Free) as [stopped [Worker Post]].
 rewrite Entry in Post.
 destruct (SR.register mode fuel pins d rest hash parts base gate jobs sharedId noMark
   tStart k old prefix failed stopped Prefix Before Worker) as [_ [Stop Full]].
 destruct (SourceParallelWorkerStopCaller.loop_frame mode fuel pins ds hash parts base gate jobs
   stride total 0 t0 program start (events text) failed [] (Fault error) Loop eq_refl)
   as [_ Same].
 exists old,failed,text,stopped. split;[exact Claims|split;[exact Phase|split;[exact Report|]]].
 split;[exact Loop|split;[exact Post|split;[exact Stop|split;[exact Full|split]]]].
 - exact (ST.join mode fuel pins ds hash parts base gate jobs sharedId noMark stride
     SR.idle_programs old tStart failed stopped true SS.ExceptionalStop prefix 3
     Claims Prefix Phase Before Same Worker).
 - intros next reply. eapply typed_exit. apply first_io_fails.
Qed.
End Fault.
End SourceParallelWorkerStopFinish.
Print Assumptions SourceParallelWorkerStopFinish.typed_exit.
Print Assumptions SourceParallelWorkerStopFinish.first_failure_exit.
