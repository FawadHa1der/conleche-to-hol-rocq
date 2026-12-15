(** ParInstall.lean nextReady and stopWorkers. Main requests a mutex
    owned by an idle worker before that worker tests the flag. Its Get
    observes the exchange, so the count and wait branch is skipped.
    After notification, the recursive nextReady reads the flag again
    and reaches Returning with the original claimed block and timing.
    This constructs a schedule from a valid stop call site. It does not
    prove reachability of the call site or completion of the task join. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopSuffixInvariant SourceParallelWorkerStopOpen
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopNoMiss
 SourceParallelWorkerStopMutex SourceParallelWorkerRefinedFoundation
 SourceParallelWorkerClaimMachine SourceParallelRefinedNotificationTransport
 SourceParallelRefinedMainQueueInvariant SourceParallelRefinedQueueCountInvariant
 SourceParallelRefinedStopInvariant SourceParallelRefinedStopWorkerFrames
 SourceSchedulerMutex SourceTypedRefProtocol SourceTypedRefHistory
 SourceTypedRefGetCall SourceTypedRefAwait.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopRace.
Import SourceParallelRefinedNotificationTransport.
Module SS:=SourceParallelWorkerStopSuffix.
Module SI:=SourceParallelWorkerStopSuffixInvariant.
Module SO:=SourceParallelWorkerStopOpen.
Module MQ:=SourceParallelRefinedMainQueueInvariant.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module Get:=SourceTypedRefGetCall.

(** Refine open_cell with an exact frame for the worker task table.
    The holder can be any current reader. *)
Lemma available hash base gate ds jobs s :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 exists ticks ready old, length ticks<=2 /\ SS.Runs s ticks ready /\
 SS.pc ready=SS.SetBegin /\ P.cell (SS.ref ready)=Some old /\ SS.tasks ready=SS.tasks s.
Proof.
 intros [_ [Workers [Main [[old Good] _]]]] At.
 unfold SS.MainStop in Main. rewrite At in Main.
 unfold P.Good in Good. revert Good.
 destruct (P.cell (SS.ref s)) as [value|] eqn:Cell; intro Good.
 - exists [],s,value. split; [repeat constructor|split; [constructor|]].
   split; [exact At|split; [exact Cell|reflexivity]].
 - destruct Good as [actor [Own _]].
   destruct (SO.holder s actor old Workers Main Own)
     as (t & flag & Nonzero & Task & Pending & Held).
   destruct flag.
   + exists [actor],(SO.released s actor old),old. split; [repeat constructor|split].
     * eapply SS.more; [exact (SO.release s actor t old Nonzero Task Pending Held)|constructor].
     * split; [exact At|split;reflexivity].
   + assert (Copied:P.threads (SS.ref (SO.copied s actor old)) actor=P.HeldGet old true).
     { unfold SO.copied. rewrite SS.stopped_ref. unfold P.update. cbn [P.threads]. apply P.same. }
     exists [actor;actor],(SO.released (SO.copied s actor old) actor old),old.
     split; [repeat constructor|split].
     * eapply SS.more; [exact (SO.duplicate s actor t old Nonzero Task Pending Held)|].
       eapply SS.more; [exact (SO.release (SO.copied s actor old) actor t old Nonzero Task Pending Copied)|constructor].
     * split; [exact At|split;reflexivity].
Qed.

Lemma request hash base gate ds jobs s old :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 P.cell (SS.ref s)=Some old ->
 exists out, SS.Runs s [0;0;0] out /\ SS.pc out=SS.LockPending /\
 P.cell (SS.ref out)=Some true /\ SS.tasks out=SS.tasks s.
Proof.
 intros [Queue [_ [Available _]]] Begin Cell.
 unfold SS.MainStop in Available. rewrite Begin in Available.
 pose proof (MQ.phase _ _ _ _ _ _ _ Queue) as Free.
 rewrite Begin in Free.
 change (M.threads (SS.mutex s) 0=M.Idle \/ M.threads (SS.mutex s) 0=M.Released) in Free.
 set (pending:=P.update (SS.ref s) 0 (P.WaitingSwap true)).
 set (written:=P.mkState (Some true)
   (P.replace (P.threads pending) 0 (P.Returned (inl old)))).
 set (lock:=M.local (SS.mutex s) 0 M.Acquiring).
 set (a:=SS.stopped s pending SS.SetPending).
 set (b:=SS.stopped a written SS.LockBegin).
 exists (SS.mutexed b lock SS.LockPending). split; [|split; [reflexivity|split;reflexivity]].
 eapply SS.more with (mid:=a).
 { apply SS.invoke_set with (raw:=pending); [exact Begin|].
   unfold H.invoke. destruct Available as [Idle|[answer Done]];
     [rewrite Idle|rewrite Done]; reflexivity. }
 eapply SS.more with (mid:=b).
 { apply SS.exchanged_set with (raw:=written) (old:=old); [reflexivity|].
   change (P.tick 0 pending=Some (written,P.Swapped 0 old true)).
   unfold P.tick. change (match P.cell (SS.ref s) with
     | None => Some (pending,@P.Silent bool unit)
     | Some v => Some (P.mkState (Some true) (P.replace (P.threads pending) 0
         (P.Returned (inl v))),P.Swapped 0 v true)
     end = Some (written,P.Swapped 0 old true)).
   rewrite Cell. reflexivity. }
 eapply SS.more with (mid:=SS.mutexed b lock SS.LockPending); [|constructor].
 apply SS.request with (raw:=lock); [reflexivity|].
 change (M.begin 0 (SS.mutex s)=Some lock). unfold M.begin.
 destruct Free as [Idle|Released]; [rewrite Idle|rewrite Released]; reflexivity.
Qed.

(** The waiting Get takes ownership, duplicates, and returns the retained
    true reply. Both calls below use this same three-tick schedule. *)
Lemma read_ticks s actor t :
 actor<>0 -> SS.tasks s actor=Some t -> R.StopPending (R.taskPC t) ->
 P.threads (SS.ref s) actor=P.WaitingGet -> P.cell (SS.ref s)=Some true ->
 exists out, SS.Runs s [actor;actor;actor] out /\ SS.pc out=SS.pc s /\
 SS.tasks out actor=Some t /\ P.cell (SS.ref out)=Some true /\
 P.threads (SS.ref out) actor=P.Returned (inl true).
Proof.
 intros Nonzero Task Pending Waiting Cell.
 set (raw:=P.mkState None (P.replace (P.threads (SS.ref s)) actor (P.HeldGet true false))).
 set (taken:=SS.stopped s raw (SS.pc s)).
 set (copied:=SO.copied taken actor true).
 assert (Held:P.threads (SS.ref taken) actor=P.HeldGet true false).
 { unfold taken. rewrite SS.stopped_ref. unfold raw. cbn [P.threads]. apply P.same. }
 assert (Copied:P.threads (SS.ref copied) actor=P.HeldGet true true).
 { unfold copied,SO.copied. rewrite SS.stopped_ref. unfold P.update. cbn [P.threads]. apply P.same. }
 exists (SO.released copied actor true). split.
 - eapply SS.more with (mid:=taken).
   { unfold taken,SS.stopped. apply SS.worker; [exact Nonzero|].
     eapply R.stop_tick with (t:=t) (event:=@P.Silent bool unit); [exact Task|exact Pending| |].
     - change (S.Fits (SS.ref s) actor). unfold S.Fits. rewrite Waiting. exact I.
     - change (P.tick actor (SS.ref s)=Some (raw,P.Silent)).
       unfold P.tick. rewrite Waiting,Cell. reflexivity. }
   eapply SS.more; [exact (SO.duplicate taken actor t true Nonzero Task Pending Held)|].
   eapply SS.more; [exact (SO.release copied actor t true Nonzero Task Pending Copied)|constructor].
 - split; [reflexivity|split; [exact Task|split; [reflexivity|]]].
   unfold SO.released. rewrite SS.stopped_ref. cbn [P.threads]. apply P.same.
Qed.

Lemma read_reply hash base gate ds jobs s actor current pending :
 SS.Valid hash base gate ds jobs s -> actor<>0 -> SS.tasks s actor=Some current ->
 S.pending (R.taskPC current)=false -> R.StopPending (R.taskPC pending) ->
 P.cell (SS.ref s)=Some true ->
 (forall raw, H.invoke bool unit actor H.Get (SS.ref s)=Some raw ->
   R.Step (SS.view s) actor (R.updated (SS.view s) actor pending (W.stopped (SS.common s) raw))) ->
 exists out, SS.Runs s [actor;actor;actor;actor] out /\ SS.pc out=SS.pc s /\
 SS.tasks out actor=Some pending /\ P.cell (SS.ref out)=Some true /\
 P.threads (SS.ref out) actor=P.Returned (inl true).
Proof.
 intros [_ [Workers _]] Nonzero Task Idle Pending Cell Invoke.
 pose proof (Workers actor Nonzero) as Fit.
 change (S.Required (S.busy (SS.tasks s) actor) (SS.ref s) actor) in Fit.
 unfold S.busy in Fit. rewrite Task in Fit.
 change (S.Required (S.pending (R.taskPC current)) (SS.ref s) actor) in Fit. rewrite Idle in Fit.
 change (Get.Available bool unit actor (SS.ref s)) in Fit.
 set (raw:=P.update (SS.ref s) actor P.WaitingGet).
 assert (Call:H.invoke bool unit actor H.Get (SS.ref s)=Some raw).
 { unfold H.invoke. destruct Fit as [Free|[answer Reply]]; [rewrite Free|rewrite Reply]; reflexivity. }
 set (runtime:=W.stopped (SS.common s) raw).
 set (mid:=SS.lift s (R.updated (SS.view s) actor pending runtime) (SS.pc s)).
 assert (Waiting:P.threads (SS.ref mid) actor=P.WaitingGet).
 { change (P.threads raw actor=P.WaitingGet). unfold raw,P.update. cbn [P.threads]. apply P.same. }
 destruct (read_ticks mid actor pending Nonzero (R.updated_same (SS.view s) actor pending runtime)
   Pending Waiting Cell) as (out & Ticks & Rest).
 exists out. split; [|exact Rest].
 eapply SS.more; [exact (SS.worker s actor _ Nonzero (Invoke raw Call))|exact Ticks].
Qed.

Lemma unlock hash base gate ds jobs s actor birth timing low high :
 SS.Valid hash base gate ds jobs s -> actor<>0 ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high R.LockedStopPending)) ->
 P.threads (SS.ref s) actor=P.Returned (inl true) ->
 exists out, SS.Runs s [actor;actor] out /\ SS.pc out=SS.pc s /\
 SS.tasks out actor=Some (R.task birth (R.Legacy (W.StopBegin timing low high))) /\
 SS.ref out=SS.ref s /\ M.owner (SS.mutex out)=None.
Proof.
 intros [Queue _] Nonzero Task Reply.
 pose proof (G.task_at (SS.view s) actor _ Task (MQ.workers _ _ _ _ _ _ _ Queue actor Nonzero)) as Fit.
 change (G.Returned (SS.view s) actor /\ G.Protected (SS.view s) actor) in Fit.
 destruct Fit as [[previous Local] Protected].
 pose proof (MQ.held_owner _ _ _ _ _ _ _ actor Queue Protected) as Owner.
 set (released:=M.leave (R.mutex (SS.view s)) actor M.Released).
 assert (Unlock:M.unlock actor (R.mutex (SS.view s))=Some released).
 { unfold M.unlock. rewrite Owner,(proj1 Protected),Nat.eqb_refl. reflexivity. }
 set (task:=R.task birth (R.Idle timing low high R.UnlockBegin)).
 set (mid:=SS.lift s (R.updated (SS.view s) actor task (R.common (SS.view s))) (SS.pc s)).
 pose proof (R.locked_true (SS.view s) actor birth timing low high Task Reply) as First.
 pose proof (R.unlock (SS.view mid) actor birth timing low high previous released
   (R.updated_same (SS.view s) actor task (R.common (SS.view s))) Local
   (proj1 (proj2 Protected)) Unlock) as Last.
 set (next:=R.task birth (R.Legacy (W.StopBegin timing low high))).
 set (runtime:=R.mutex_common (SS.view mid) released).
 exists (SS.lift mid (R.updated (SS.view mid) actor next runtime) (SS.pc mid)).
 split.
 - eapply SS.more; [exact (SS.worker s actor _ Nonzero First)|].
   eapply SS.more; [exact (SS.worker mid actor _ Nonzero Last)|constructor].
 - split; [reflexivity|split; [exact (R.updated_same (SS.view mid) actor next runtime)|split;reflexivity]].
Qed.

Lemma notify hash base gate ds jobs s actor birth timing low high :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.LockPending ->
 M.owner (SS.mutex s)=None ->
 SS.tasks s actor=Some (R.task birth (R.Legacy (W.StopBegin timing low high))) ->
 exists out, SS.Runs s [0;0;0] out /\ SS.pc out=SS.Next /\ SS.ref out=SS.ref s /\
 SS.tasks out actor=Some (R.task birth (R.Legacy (W.StopBegin timing low high))).
Proof.
 intros [Queue _] At Free Task.
 pose proof (MQ.phase _ _ _ _ _ _ _ Queue) as Main.
 rewrite At in Main. change (M.threads (SS.mutex s) 0=M.Acquiring) in Main.
 set (claimed:=M.claim (SS.mutex s) 0).
 set (a:=SS.mutexed s claimed SS.Unlock).
 set (b:=SS.mutexed a (M.leave claimed 0 M.Released) SS.NotifyAll).
 exists (SS.notified b). split.
 - eapply SS.more with (mid:=a).
   { apply SS.acquire with (raw:=claimed); [exact At|].
     unfold M.acquire. rewrite Free,Main. reflexivity. }
   eapply SS.more with (mid:=b).
   { apply SS.unlock with (raw:=M.leave claimed 0 M.Released); reflexivity. }
   eapply SS.more; [apply SS.notify_all;reflexivity|constructor].
 - split; [reflexivity|split; [reflexivity|]].
   change (option_map wake_task (SS.tasks s actor)=Some (R.task birth (R.Legacy (W.StopBegin timing low high)))).
   rewrite Task. reflexivity.
Qed.

Lemma recursive_read hash base gate ds jobs s actor birth timing low high :
 SS.Valid hash base gate ds jobs s -> actor<>0 ->
 SS.tasks s actor=Some (R.task birth (R.Legacy (W.StopBegin timing low high))) ->
 P.cell (SS.ref s)=Some true ->
 exists out, SS.Runs s [actor;actor;actor;actor;actor] out /\ SS.pc out=SS.pc s /\
 P.cell (SS.ref out)=Some true /\
 SS.tasks out actor=Some (R.task birth (R.Legacy (W.Returning timing low high))).
Proof.
 intros Valid Nonzero Task Cell.
 set (waiting:=R.task birth (R.Legacy (W.StopWaiting timing low high))).
 destruct (read_reply hash base gate ds jobs s actor _ waiting Valid Nonzero Task eq_refl I Cell
   (fun raw call => R.recurrent_invoke (SS.view s) actor birth timing low high raw Task call))
   as (mid & Read & At & Waiting & Written & Reply).
 pose proof (R.recurrent_reply (SS.view mid) actor birth timing low high true Waiting Reply) as Last.
 set (next:=R.task birth (R.Legacy (W.Returning timing low high))).
 exists (SS.lift mid (R.updated (SS.view mid) actor next (R.common (SS.view mid))) (SS.pc mid)).
 split.
 - eapply (SourceParallelWorkerStopCleanup.append _ _ _ Read [actor]).
   eapply SS.more; [exact (SS.worker mid actor _ Nonzero Last)|constructor].
 - split; [exact At|split; [exact Written|exact (R.updated_same (SS.view mid) actor next (R.common (SS.view mid)))]].
Qed.

(** The witness records where main was actually blocked and which
    worker ran. Up to two initial ticks can belong to a third reader. *)
Theorem stop_while_locked hash base gate ds jobs s actor birth timing low high :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin ->
 SS.tasks s actor=Some (R.task birth (R.Idle timing low high R.LockedStopBegin)) ->
 exists ticks blocked out,
 length ticks<=2 /\ actor<>0 /\
 SS.Runs s (ticks++[0;0;0]) blocked /\ SS.pc blocked=SS.LockPending /\
 M.owner (SS.mutex blocked)=Some actor /\ M.acquire 0 (SS.mutex blocked)=None /\
 SS.Runs blocked [actor;actor;actor;actor;actor;actor;0;0;0;actor;actor;actor;actor;actor] out /\
 SS.pc out=SS.Next /\ P.cell (SS.ref out)=Some true /\
 SS.tasks out actor=Some (R.task birth (R.Legacy (W.Returning timing low high))) /\
 (forall other, M.threads (SS.mutex out) other<>M.Sleeping).
Proof.
 intros Valid Begin Task.
 pose proof (proj1 (SourceParallelWorkerStopMutex.selected hash base gate ds jobs s actor _
   Valid Begin Task)) as Nonzero.
 destruct (available hash base gate ds jobs s Valid Begin)
   as (ticks & ready & old & Bound & Start & At & Cell & Table).
 pose proof (SI.preserved hash base gate ds jobs _ _ _ Start Valid) as Ready.
 destruct (request hash base gate ds jobs ready old Ready At Cell)
   as (blocked & Request & Locked & Written & Tasks).
 pose proof (SourceParallelWorkerStopCleanup.append _ _ _ Start _ _ Request) as Prefix.
 pose proof (SI.preserved hash base gate ds jobs _ _ _ Prefix Valid) as Blocked.
 assert (Selected:SS.tasks blocked actor=Some (R.task birth (R.Idle timing low high R.LockedStopBegin))).
 { rewrite Tasks,Table. exact Task. }
 pose proof (G.task_at (SS.view blocked) actor _ Selected
   (MQ.workers _ _ _ _ _ _ _ (proj1 Blocked) actor Nonzero)) as Fit.
 change (G.Returned (SS.view blocked) actor /\ G.Protected (SS.view blocked) actor) in Fit.
 assert (Owner:M.owner (SS.mutex blocked)=Some actor).
 { exact (MQ.held_owner _ _ _ _ _ _ _ actor (proj1 Blocked) (proj2 Fit)). }
 set (pending:=R.task birth (R.Idle timing low high R.LockedStopPending)).
 destruct (read_reply hash base gate ds jobs blocked actor _ pending Blocked Nonzero Selected
   eq_refl I Written
   (fun raw call => R.locked_invoke (SS.view blocked) actor birth timing low high raw Selected call))
   as (read & GetFlag & Reading & Pending & TrueCell & Reply).
 pose proof (SI.preserved hash base gate ds jobs _ _ _ GetFlag Blocked) as Read.
 destruct (unlock hash base gate ds jobs read actor birth timing low high Read Nonzero Pending Reply)
   as (free & Unlock & Released & Recur & Frame & Free).
 pose proof (SI.preserved hash base gate ds jobs _ _ _ Unlock Read) as Unlocked.
 destruct (notify hash base gate ds jobs free actor birth timing low high Unlocked
   (eq_trans Released (eq_trans Reading Locked)) Free Recur)
   as (awake & Notify & Next & Same & RecurAt).
 pose proof (SI.preserved hash base gate ds jobs _ _ _ Notify Unlocked) as Awake.
 assert (TrueNow:P.cell (SS.ref awake)=Some true).
 { rewrite Same,Frame. exact TrueCell. }
 destruct (recursive_read hash base gate ds jobs awake actor birth timing low high Awake
   Nonzero RecurAt TrueNow) as (out & Return & PC & Done & Returned).
 pose proof (SourceParallelWorkerStopCleanup.append _ _ _ Notify _ _ Return) as Tail.
 pose proof (SourceParallelWorkerStopCleanup.append _ _ _ Unlock _ _ Tail) as Rest.
 pose proof (SourceParallelWorkerStopCleanup.append _ _ _ GetFlag _ _ Rest) as Suffix.
 pose proof (SourceParallelWorkerStopCleanup.append _ _ _ Prefix _ _ Suffix) as Run.
 assert (End:SS.pc out=SS.Next) by exact (eq_trans PC Next).
 pose proof (SourceParallelWorkerStopNoMiss.no_missed_stop hash base gate ds jobs _ _ _
   Run Valid Begin End) as Safe.
 exists ticks,blocked,out. split; [exact Bound|split; [exact Nonzero|]].
 split; [exact Prefix|split; [exact Locked|split; [exact Owner|]]].
 split; [unfold M.acquire;rewrite Owner;reflexivity|].
 split; [exact Suffix|split; [exact End|split; [exact Done|]]].
 split; [exact Returned|exact (proj1 (proj2 Safe))].
Qed.
End SourceParallelWorkerStopRace.
Print Assumptions SourceParallelWorkerStopRace.stop_while_locked.
