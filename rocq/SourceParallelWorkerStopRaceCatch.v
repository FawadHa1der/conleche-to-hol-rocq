(** ParInstall.lean commitLoop and parInstall catch. Before registration
    workers can interleave with allocation and reach the idle lock. No
    claim or idle instruction mutates Live, so the real first report is
    callable and either stderr operation may raise. This catch follows
    the worker-selected suffix through notification, recursive worker
    return and the resolveAll walk. The suffix projects to the extended
    primitive trace, not to a Notify call that freezes the stop reference. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceIOEffects
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopSuffixInvariant SourceParallelWorkerStopCleanup
 SourceParallelWorkerStopNoMiss SourceParallelWorkerStopRace
 SourceParallelWorkerStopCaller SourceParallelWorkerStopReachable
 SourceParallelInstallSpawnPrefix SourceParallelInstallHeartbeat
 SourceParallelCallerMachine SourceParallelRuntimeControlledLoop
 SourceParallelRuntimeControlledHeartbeat SourceParallelRuntimeControlledReport
 SourceParallelRuntimeMixedLive SourceParallelRuntimeMachine
 SourceParallelRuntimeLiveControl SourceParallelRuntimeLiveProgress
 SourceParallelRuntimeCleanupTrace SourceParallelHeldEntryRuntime
 SourceParallelPostCommitIO SourcePromiseReportedProgram SourcePublishedCommit
 SourcePromiseArrayHistory SourceSchedulerMutex SourceSerialHeartbeat
 SourceParallelWorkerStopMutex SourceParallelRefinedQueueCountInvariant.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelWorkerStopRaceCatch.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation live := (C.live W.Value).

Lemma claim_live ds hash base gate jobs sharedId noMark before actors after :
 W.Runs ds hash base gate jobs sharedId noMark before actors after ->
 live (W.common after)=live (W.common before).
Proof.
 intro Run. induction Run as [s|s actor mid actors after First Rest IH].
 - reflexivity.
 - rewrite IH. destruct First;reflexivity.
Qed.

Lemma refined_live before actors after :
 R.Runs before actors after -> live (R.common after)=live (R.common before).
Proof.
 intro Run. induction Run as [s|s actor mid actors after First Rest IH].
 - reflexivity.
 - rewrite IH. destruct First;reflexivity.
Qed.

(** Reattach a real live-machine trace to the current caller, retaining
    that caller's queue, stop, self statistics and newly allocated counters. *)
Lemma reattach before after current now label text :
 live current=live before -> SourceParallelRuntimeControlledReport.Call 0 now label before after text ->
 SourceParallelRuntimeControlledReport.Call 0 now label current (SourceParallelRuntimeLiveProgress.attached W.Value current (live after)) text.
Proof.
 intros Same (previous & visits & At & Run & Frame & Returned).
 change (C.live SourceParallelRuntimeMixedLive.Value current =
         C.live SourceParallelRuntimeMixedLive.Value before) in Same.
 exists previous,visits. split; [rewrite Same;exact At|split].
 - unfold SourceParallelRuntimeMachine.entered,SourceParallelRuntimeControlledReport.count.
   cbn [C.live]. rewrite Same. exact Run.
 - split; [reflexivity|exact Returned].
Qed.

(** The three instructions following exhaustion of the local block can
    run before Main stores the drain closure. *)
Lemma enter hash base gate ds jobs s actor birth timing low high :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Legacy (W.WaitBoundary timing low high))) ->
 M.owner (SS.mutex s)=None ->
 exists locked, R.Runs (SS.view s) [actor;actor;actor] locked /\
 R.mainPC locked=R.mainPC (SS.view s) /\
 R.tasks locked actor=Some (R.task birth (R.Idle timing low high R.LockedStopBegin)).
Proof.
 intros Valid At Task Free.
 destruct (SourceParallelWorkerStopMutex.selected hash base gate ds jobs s actor _ Valid At Task)
   as [Nonzero [Queue [[previous Local] Idle]]].
 set (initial:=SS.view s).
 set (first:=R.task birth (R.Idle timing low high R.LockBegin)).
 set (ready:=R.updated initial actor first (R.common initial)).
 set (lock:=M.local (R.mutex initial) actor M.Acquiring).
 assert (Request:M.begin actor (R.mutex initial)=Some lock).
 { unfold M.begin. change (SourceParallelRefinedQueueCountInvariant.Free initial actor) in Idle.
   destruct Idle as [Idle|Released]; [rewrite Idle|rewrite Released];reflexivity. }
 set (pending:=R.task birth (R.Idle timing low high R.LockPending)).
 set (wait:=R.updated ready actor pending (R.mutex_common ready lock)).
 assert (Acquire:M.acquire actor lock=Some (M.claim lock actor)).
 { unfold M.acquire. change (M.owner lock=None) in Free. rewrite Free.
   change (match M.replace (M.threads (R.mutex initial)) actor M.Acquiring actor with
     | M.Acquiring | M.Reacquiring => Some (M.claim lock actor) | _ => None end =
     Some (M.claim lock actor)).
   rewrite M.same. reflexivity. }
 set (task:=R.task birth (R.Idle timing low high R.LockedStopBegin)).
 set (runtime:=R.mutex_common wait (M.claim lock actor)).
 exists (R.updated wait actor task runtime).
 split; [|split; [reflexivity|exact (R.updated_same wait actor task runtime)]].
 eapply R.more; [exact (R.wait_entry initial actor birth timing low high Task)|].
 eapply R.more; [exact (R.request ready actor birth timing low high previous lock
   (R.updated_same initial actor first (R.common initial)) Local Request)|].
 eapply R.more; [exact (R.acquire wait actor birth timing low high previous (M.claim lock actor)
   (R.updated_same ready actor pending (R.mutex_common ready lock)) Local Acquire)|constructor].
Qed.

Section Catch.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (rest:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool) (tStart k total:nat) (times:SourceParallelPostCommitIO.Times)
 (ms ns:nat) (flush:bool) (error:Text).
Local Notation ds := (d::rest).
Local Notation stride := (Datatypes.S k).
Local Notation t0 := (SourceParallelPostCommitIO.t0 times).
Local Notation programs := SourceParallelWorkerStopReachable.idle_programs.
Local Notation initial := (W.initial ds hash base gate jobs stride programs).
Local Notation fresh := (C.initial W.Value ds hash base gate jobs stride programs).
Local Notation start := (fun entry => SourceParallelInstallSpawnPrefix.countersNew (R.common entry)).
Local Notation report_call := (SourceParallelRuntimeControlledReport.Call 0 ns (SourceParallelInstallHeartbeat.label ds)).
Local Notation events := (SourceParallelWorkerStopReachable.first_trace d total t0 ms ns flush error).
Local Notation program := (SourcePromiseReportedProgram.run mode fuel pins
 (SourcePublishedCommit.counters ds hash parts) ds).
Local Notation loop := (SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash
 parts base gate jobs 0 stride total t0 program).
Local Notation history := (W.Runs ds hash base gate jobs sharedId noMark initial).
Local Notation steps := (SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts base gate jobs 0 sharedId noMark).
Local Notation trace := (SourceParallelHeldEntryRuntime.Trace mode fuel pins ds hash parts base gate jobs).

Lemma fault prior old later entry :
 history prior old -> R.Runs (R.embed old) later entry ->
 exists failed text, report_call (start entry) failed text /\
 loop (start entry) (events text) failed [] (Fault error).
Proof.
 intros Prefix Later.
 assert (Same:live (start entry)=live fresh).
 { change (live (R.common entry)=live fresh).
   rewrite (refined_live _ _ _ Later),R.embedded_common,
     (claim_live _ _ _ _ _ _ _ _ _ _ Prefix). reflexivity. }
 destruct (SourceParallelRuntimeControlledReport.complete mode fuel pins ds hash parts base gate jobs 0 stride programs
   [fresh] fresh SourceParallelRuntimeMixedLive.Done ns (SourceParallelInstallHeartbeat.label ds)
   ltac:(constructor) eq_refl) as (after & text & Actual).
 pose proof (reattach fresh after (start entry) _ _ text Same Actual) as Call.
 set (failed:=SourceParallelRuntimeLiveProgress.attached W.Value (start entry) (live after)).
 exists failed,text. split; [exact Call|].
 unfold SourcePromiseReportedProgram.run. cbn [SourcePromiseReportedProgram.loop].
 apply SourceParallelRuntimeControlledLoop.failed.
 unfold SourceParallelRuntimeControlledHeartbeat.Call.
 assert (Due:SourceSerialHeartbeat.due stride 0=true).
 { unfold SourceSerialHeartbeat.due. rewrite Nat.mod_small by lia. reflexivity. }
 rewrite Due. exists ms,ns,text. eexists.
 split; [exact Call|split; [exact (SourceParallelWorkerStopReachable.fault_output flush _ error)|reflexivity]].
Qed.

(** Registration uses this very entry's task table and this failed
    runtime. Both the actual primitive history and resolveAll walk end
    at the same concrete states as the worker schedule. *)
Definition Caught entry tasks actor birth timing low high failed out :=
 exists ticks written,
 steps (SourceParallelInstallSpawnPrefix.state (R.common entry) (R.origins entry) (R.drainRef entry) (R.mainPC entry))
   [SourceParallelInstallSpawnPrefix.DrainStored tasks ticks;SourceParallelInstallSpawnPrefix.CountersAllocated]
   (SourceParallelInstallSpawnPrefix.state (start entry) (R.origins entry) written (SourceParallelInstallSpawnPrefix.CommitReady tStart tasks)) /\
 let s:=SourceParallelWorkerStopCaller.incoming entry tStart tasks written failed true SS.ExceptionalStop in
 exists first blocked mid visits,
 length first<=2 /\ actor<>0 /\
 SS.Runs s (first++[0;0;0]) blocked /\ SS.pc blocked=SS.LockPending /\
 M.owner (SS.mutex blocked)=Some actor /\ M.acquire 0 (SS.mutex blocked)=None /\
 SS.Runs blocked [actor;actor;actor;actor;actor;actor;0;0;0;actor;actor;actor;actor;actor] mid /\
 trace failed visits (SS.common mid) /\
 SS.site mid=SS.ExceptionalStop /\ SS.resolveAll mid=true /\
 SS.tasks mid actor=Some (R.task birth (R.Legacy (W.Returning timing low high))) /\
 Cleanup mid out /\ Effects mid out /\ Serial (length ds) out /\
 CT.stopped W.Value out /\ Readable out.

Theorem locked_fault prior old later entry tasks actor birth timing low high :
 history prior old -> R.Runs (R.embed old) later entry ->
 R.mainPC entry=SourceParallelInstallSpawnPrefix.RegisterDrain tStart tasks ->
 R.tasks entry actor=Some (R.task birth (R.Idle timing low high R.LockedStopBegin)) ->
 exists failed text out,
 report_call (start entry) failed text /\
 loop (start entry) (events text) failed [] (Fault error) /\
 Caught entry tasks actor birth timing low high failed out.
Proof.
 intros Prefix Later Phase Task.
 destruct (fault prior old later entry Prefix Later) as (failed & text & Call & Loop).
 destruct (SourceParallelWorkerStopCaller.exceptional mode fuel pins ds hash parts base gate jobs sharedId noMark
   stride total times programs prior old later entry tStart tasks Prefix Later Phase
   (events text) failed error Loop) as [Reached _].
 destruct Reached as (ticks & written & Drain & Mutex & Valid & Initial & _).
 set (s:=SourceParallelWorkerStopCaller.incoming entry tStart tasks written failed true SS.ExceptionalStop).
 destruct (SourceParallelWorkerStopRace.stop_while_locked hash base gate ds jobs s actor
   birth timing low high Valid eq_refl Task)
   as (first & blocked & mid & Bound & Nonzero & Request & Locked & Owner & Blocked &
       Release & Next & Full & Returned & AwakeNow).
 pose proof (append _ _ _ Request _ _ Release) as Run.
 destruct (SI.extended_history mode fuel pins ds hash parts base gate jobs _ _ _ Run Valid)
   as [visits Physical].
 pose proof (NM.no_missed_stop hash base gate ds jobs _ _ _ Run Valid eq_refl Next) as Safe.
 destruct (suffix_frame _ _ _ Run) as [Flag [Site Slots]].
 change (SS.resolveAll mid=true) in Flag.
 change (slots (SS.common s)=repeat (Q.initial D.Slot) (length ds)) in Initial.
 rewrite Initial in Slots.
 assert (Good:AH.Good D.Slot (slots (SS.common mid))).
 { rewrite Slots. apply AH.initial. }
 destruct (serial _ _ Slots) as [out [Calls All]].
 assert (Walk:Cleanup mid out).
 { split; [exact Next|]. rewrite Flag. exact (conj Full Calls). }
 pose proof (effects _ _ Walk Safe Good) as EffectsNow.
 pose proof EffectsNow as Result.
 destruct Result as [_ [_ [_ [_ [_ [Stopped _]]]]]].
 exists failed,text,out. split; [exact Call|split; [exact Loop|]].
 exists ticks,written. split; [exact Drain|].
 exists first,blocked,mid,visits. split; [exact Bound|split; [exact Nonzero|]].
 split; [exact Request|split; [exact Locked|split; [exact Owner|split; [exact Blocked|]]]].
 split; [exact Release|split; [exact Physical|split; [exact Site|split; [exact Flag|]]]].
 split; [exact Returned|split; [exact Walk|split; [exact EffectsNow|split; [exact All|]]]].
 exact (Stopped Flag).
Qed.

(** In particular it is enough for a worker to have reached the
    exhausted-cursor boundary before registration with an available
    mutex. No stop, heartbeat, loop, or cleanup premise is required. *)
Theorem exhausted_fault prior old tasks actor birth timing low high :
 history prior old -> W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart tasks ->
 W.workers old actor=Some (W.task birth (W.WaitBoundary timing low high)) ->
 M.owner (R.mutex (R.embed old))=None ->
 exists entry failed text out,
 R.Runs (R.embed old) [actor;actor;actor] entry /\
 R.mainPC entry=SourceParallelInstallSpawnPrefix.RegisterDrain tStart tasks /\
 R.tasks entry actor=Some (R.task birth (R.Idle timing low high R.LockedStopBegin)) /\
 report_call (start entry) failed text /\
 loop (start entry) (events text) failed [] (Fault error) /\
 Caught entry tasks actor birth timing low high failed out.
Proof.
 intros Prefix Phase Task Free.
 set (s:=SS.at_set_begin (R.embed old) true SS.ExceptionalStop).
 pose proof (SI.initialized_entry_fit mode fuel pins ds hash parts base gate jobs sharedId
   noMark stride programs prior old [] (R.embed old) true SS.ExceptionalStop Prefix
   (R.done (R.embed old))) as Valid.
 destruct (enter hash base gate ds jobs s actor birth timing low high Valid eq_refl
   (R.embedded_task_at old actor _ Task) Free) as (entry & Run & Same & Selected).
 change (R.Runs (R.embed old) [actor;actor;actor] entry) in Run.
 assert (At:R.mainPC entry=SourceParallelInstallSpawnPrefix.RegisterDrain tStart tasks) by exact (eq_trans Same Phase).
 destruct (locked_fault prior old _ entry tasks actor birth timing low high Prefix Run At Selected)
   as (failed & text & out & Rest).
 exists entry,failed,text,out.
 split; [exact Run|split; [exact At|split; [exact Selected|exact Rest]]].
Qed.
End Catch.
End SourceParallelWorkerStopRaceCatch.
Print Assumptions SourceParallelWorkerStopRaceCatch.locked_fault.
Print Assumptions SourceParallelWorkerStopRaceCatch.exhausted_fault.
