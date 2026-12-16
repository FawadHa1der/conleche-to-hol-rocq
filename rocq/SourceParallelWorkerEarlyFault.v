(** The first report can fail while the worker already owns key zero.
    Replay registration, the physical report, six main instructions
    and serial resolveAll. Registration and the captured worker history
    refer to exactly the same stored closure and task origins. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats SourceIOEffects
 SourceParallelWorkerEarlyClaim SourceParallelWorkerCleanupInstaller
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerStopReachable
 SourceParallelWorkerStopRaceCatch SourceParallelInstallSpawnPrefix
 SourceParallelRuntimeControlledLoop SourceParallelRuntimeControlledReport
 SourceParallelRuntimeLiveProgress SourceParallelInstallHeartbeat
 SourceParallelPostCommitIO SourcePublishedCommit SourcePromiseReportedProgram
 SourceParallelCallerMachine SourceParallelWorkerRegisteredHistory
 SourceParallelWorkerStopCaller SourceParallelWorkerStopCleanup
 SourceParallelWorkerStopSuffix SourceParallelWorkerStopSuffixInvariant
 SourceParallelWorkerStopRun SourceParallelWorkerStopDrain
 SourceParallelWorkerInstallDrain SourceParallelSelectedTiming
 SourceParallelHeldEntryRuntime SourceParallelRuntimeCleanupTrace.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelWorkerEarlyFault.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation caller := (C.caller W.Value).
Local Notation live := (C.live W.Value).
Local Notation holding := SourceParallelWorkerCleanupInstaller.Holding.

(** Main's notifyAll would update a sleeper. These particular workers
    are either installing or at the top of the loop. *)
Lemma main_frame s actors mid :
 SS.Runs s actors mid -> Forall (fun actor=>actor=0) actors ->
 (forall cells, holding (caller (SS.common s)) cells -> holding (caller (SS.common mid)) cells) /\
 (forall i birth pc,SS.tasks s i=Some (R.task birth (R.Legacy pc)) ->
    SS.tasks mid i=Some (R.task birth (R.Legacy pc))).
Proof.
 intro Steps. induction Steps as [s|s actor next actors mid Head Tail IH];intro Main.
 - split;intros;assumption.
 - apply Forall_cons_iff in Main. destruct Main as [Zero Others].
   destruct (IH Others) as [Claim Tasks]. split.
   + intros cells Before. apply Claim.
     destruct Head;try exact Before;congruence.
   + intros i birth pc Before. apply Tasks.
     destruct Head as [s raw At Invoke|s raw At Tick|s raw old At Tick|
       s raw At Call|s raw At Call|s raw At Call|s At|s actor out Nonzero Step];
       try exact Before.
     * change (option_map wake_task (SS.tasks s i)=Some (R.task birth (R.Legacy pc))).
       rewrite Before. reflexivity.
     * contradiction.
Qed.

Section Schedule.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (rest:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate others sharedId:nat)
 (tStart k total:nat) (times:SourceParallelPostCommitIO.Times)
 (ms ns:nat) (flush:bool) (error:Text).
Local Notation ds := (d::rest).
Local Notation jobs := (Datatypes.S others).
Local Notation stride := (Datatypes.S k).
Local Notation programs := SourceParallelWorkerStopReachable.idle_programs.
Local Notation prior := (SourceParallelWorkerEarlyClaim.schedule others).
Local Notation cells := (SourceParallelWorkerEarlyClaim.untouched (length rest)).
Local Notation birth := (SourceParallelWorkerStopDrain.birth sharedId true).
Local Notation pc := (SourceParallelWorkerEarlyClaim.worker (length ds)).
Local Notation fresh := (C.initial W.Value ds hash base gate jobs stride programs).
Local Notation attach := (SourceParallelRuntimeLiveProgress.attached W.Value).
Local Notation initial := (W.initial ds hash base gate jobs stride programs).
Local Notation start := (fun old=>SourceParallelInstallSpawnPrefix.countersNew (W.common old)).
Local Notation create := (W.Runs ds hash base gate jobs sharedId true initial prior).
Local Notation t0 := (SourceParallelPostCommitIO.t0 times).
Local Notation report_call := (SourceParallelRuntimeControlledReport.Call 0 ns (SourceParallelInstallHeartbeat.label ds)).
Local Notation events := (SourceParallelWorkerStopReachable.first_trace d total t0 ms ns flush error).
Local Notation program := (SourcePromiseReportedProgram.run mode fuel pins
 (SourcePublishedCommit.counters ds hash parts) ds).
Local Notation loop := (SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash
 parts base gate jobs 0 stride total t0 program).
Local Notation ready := (SourceParallelWorkerInstallDrain.LiveReady mode fuel pins ds hash parts base gate jobs).
Local Notation stopActors := ([0;0;0;0;0;0]).
Local Notation handles := (seq 0 jobs).
Local Notation store := (SourceParallelWorkerRegisteredHistory.Register mode fuel pins ds hash parts base gate jobs sharedId true).
Local Notation incoming := SourceParallelWorkerStopCaller.incoming.
Local Notation history := (SourceParallelWorkerRegisteredHistory.History mode fuel pins ds hash parts base gate jobs sharedId true
 stride programs prior).
Local Notation trace := (SourceParallelHeldEntryRuntime.Trace mode fuel pins ds hash parts base gate jobs).

Lemma live_ready old failed text saved mid out :
 create old -> report_call (start old) failed text ->
 SS.Runs (incoming (R.embed old) tStart handles saved failed true SS.ExceptionalStop) stopActors mid ->
 Effects mid out -> ready out.
Proof.
 intros Run Actual Stop EffectsNow.
 assert (Same:live fresh=live (start old)).
 { change (live fresh=live (W.common old)).
   rewrite (SourceParallelWorkerStopRaceCatch.claim_live _ _ _ _ _ _ _ _ _ _ Run). reflexivity. }
 pose proof (SourceParallelWorkerStopRaceCatch.reattach _ failed fresh _ _ _ Same Actual) as Reported.
 destruct (SourceParallelRuntimeControlledReport.actual mode fuel pins ds hash parts base gate jobs 0 _ _ _ _ _ Reported)
   as [visits Trace].
 exists stride,programs,(attach fresh (live failed)),visits.
 split;[exact Trace|split].
 - rewrite (CT.frame W.Value _ _ (proj1 EffectsNow)).
   change (live (SS.common mid)=live failed).
   rewrite (SourceParallelSelectedTiming.live_stop _ _ _ Stop). reflexivity.
 - intro i. exact (SourceParallelWorkerInstallDrain.remain_idle 0 _ fresh (attach fresh (live failed)) _
     (Datatypes.S i) Reported ltac:(discriminate) eq_refl).
Qed.

Definition Caught old failed mid log out :=
 create old /\
 exists text visits,
 report_call (start old) failed text /\
 loop (start old) (events text) failed [] (Fault error) /\
 store (R.embed old) tStart handles (SS.drainRef mid) /\
 SS.Runs (incoming (R.embed old) tStart handles (SS.drainRef mid) failed true SS.ExceptionalStop)
   stopActors mid /\
 history old [] (R.embed old) tStart handles failed true SS.ExceptionalStop stopActors mid log /\
 trace failed visits (SS.common mid) /\
 SS.Valid hash base gate ds jobs mid /\ Cleanup mid out /\ Effects mid out /\
 Serial (length ds) out /\ ready out /\ holding (caller out) cells /\
 forall i,i<jobs -> SS.tasks mid (Datatypes.S i)=Some (R.task (birth i) (R.Legacy (pc i))).

Theorem reached : exists old failed mid log out,Caught old failed mid log out.
Proof.
 destruct (SourceParallelWorkerEarlyClaim.reached d rest hash base gate others sharedId true tStart k)
   as (old & Run & Main & Cell & Owner & Held & Tasks).
 assert (Embed:R.Runs (R.embed old) [] (R.embed old)) by constructor.
 destruct (SourceParallelWorkerStopRaceCatch.fault mode fuel pins d rest hash parts base gate jobs sharedId
   true k total times ms ns flush error _ _ _ _ Run Embed) as (failed & text & Actual & Loop).
 pose proof (SourceParallelWorkerStopCaller.loop_frame mode fuel pins ds hash parts base gate jobs
   stride total 0 _ _ _ _ _ _ _ Loop eq_refl) as Frame.
 destruct (SourceParallelWorkerRegisteredHistory.registered mode fuel pins ds hash parts base gate jobs sharedId true
   stride programs prior old [] (R.embed old) tStart handles Run Embed Main)
   as (_ & _ & saved & Register & Continue).
 set (s:=incoming (R.embed old) tStart handles saved failed true SS.ExceptionalStop).
 pose proof (SI.initialized_entry_fit mode fuel pins ds hash parts base gate jobs sharedId true
   stride programs prior old [] (R.embed old) true SS.ExceptionalStop Run Embed) as Entry.
 destruct (SourceParallelWorkerStopCaller.transport hash base gate ds jobs (R.embed old) tStart handles
   saved failed true SS.ExceptionalStop Frame Entry) as (Valid & Mutex & Initial).
 assert (Closed:P.cell (SS.ref s)=Some false).
 { change (P.cell (C.stop W.Value failed)=Some false).
   rewrite (proj2 Frame). exact Cell. }
 assert (Free:M.owner (SS.mutex s)=None) by exact (eq_trans (f_equal M.owner Mutex) Owner).
 pose proof Valid as Pre.
 destruct Pre as [Queue [Workers [Available Value]]].
 destruct (SourceParallelWorkerStopRun.main_run s false eq_refl Available Closed Free
   (proj2 (proj2 (proj2 (proj2 Queue))))) as (mid & Stop & Next & Full).
 destruct (Continue failed true SS.ExceptionalStop stopActors mid Frame Stop)
   as (Saved & EndState & log & History).
 destruct (SI.extended_history mode fuel pins ds hash parts base gate jobs _ _ _ Stop Valid)
   as [visits Physical].
 pose proof (NM.no_missed_stop hash base gate ds jobs _ _ _ Stop Valid eq_refl Next) as Safe.
 destruct (suffix_frame _ _ _ Stop) as (Flag & Site & Slots).
 change (SS.resolveAll mid=true) in Flag.
 change (slots (SS.common s)=slots (W.common old)) in Initial.
 rewrite Initial,(claim_slots _ _ _ _ _ _ _ _ _ _ Run) in Slots.
 change (slots (SS.common mid)=repeat (Q.initial D.Slot) (length ds)) in Slots.
 assert (Good:AH.Good D.Slot (slots (SS.common mid))) by (rewrite Slots;apply AH.initial).
 destruct (serial _ _ Slots) as (out & Calls & SerialRun).
 assert (Walk:Cleanup mid out) by (split;[exact Next|rewrite Flag;exact (conj Full Calls)]).
 pose proof (effects _ _ Walk Safe Good) as EffectsNow.
 destruct (main_frame _ _ _ Stop ltac:(repeat constructor)) as [Ticket Same].
 exists old,failed,mid,log,out. split;[exact Run|].
 exists text,visits. split;[exact Actual|split;[exact Loop|]].
 split;[rewrite Saved;exact Register|split;[rewrite Saved;exact Stop|]].
 split;[exact History|split;[exact Physical|split;[exact EndState|split;[exact Walk|]]]].
 split;[exact EffectsNow|split;[exact SerialRun|split;[exact (live_ready old failed text saved mid out Run Actual Stop EffectsNow)|]]].
 split.
 - rewrite (CT.frame W.Value _ _ (proj1 EffectsNow)).
   assert (Begin:holding (caller failed) cells) by (rewrite (proj1 Frame);exact Held).
   exact (Ticket cells Begin).
 - intros i Bound. apply Same. exact (R.embedded_task_at old _ _ (Tasks _ Bound)).
Qed.
End Schedule.
End SourceParallelWorkerEarlyFault.
Print Assumptions SourceParallelWorkerEarlyFault.reached.
