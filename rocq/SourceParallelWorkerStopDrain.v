(** ParInstall.lean 666-676, 994-1002. On the schedule in which Main
    stops before workers first run, an occupied stop cell is sufficient
    for every worker to take the true branch. Construct the task table
    from the allocated ledger. Each wait then runs its own worker,
    publishes the returned stats and reads that immutable reply.
    Actor S i is an abstract assignment for handle and lane i.
    This does not schedule any already selected installation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats
 SourceParallelWorkerTaskStore SourceParallelStoredTaskEffects
 SourceParallelTaskEffects SourceParallelTaskReport SourceParallelInstallTaskOrigins
 SourceParallelReadWorkerSelection SourceParallelReadNextReadyProgram
 SourceParallelRuntimeNextReadyCursor SourceParallelRuntimeNextReadyPrelude
 SourceParallelRuntimeControlledStopRead SourceSchedulerNextReadyControl
 SourceParallelRuntimeReferences SourceParallelRuntimeControlledStopFlag
 SourceParallelRuntimeControlledStopSync SourceParallelRuntimeControlledStopNotify
 SourceParallelRuntimeCleanupTrace SourceParallelCallerMachine
 SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefOccupiedGet
 SourceTypedRefTickRuns SourceTypedRefSwapFinishControl SourceTypedRefSwapCall
 SourceTypedRefSwapObservers SourceParallelWorkerStopCleanup
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerStopSuffix.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopDrain.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Module T:=SourceParallelWorkerTaskStore.
Module TE:=SourceParallelStoredTaskEffects.
Module E:=SourceParallelTaskEffects.
Module Dn:=SourceParallelTaskReport.
Module O:=SourceParallelInstallTaskOrigins.
Module StopRead:=SourceParallelRuntimeControlledStopRead.
Module Tick:=SourceTypedRefTickRuns.
Module NC:=SourceSchedulerNextReadyControl.
Module WS:=SourceParallelReadWorkerSelection.
Local Notation stop := (C.stop T.Value).

Definition Ready runtime :=
 P.Good true (stop runtime) /\ P.cell (stop runtime)=Some true /\
 forall actor,G.Available bool unit actor (stop runtime).

Lemma ready_after_stop before mid out :
 stop before=P.initial false ->
 SourceParallelRuntimeControlledStopSync.Executed T.Value 0 before (SS.common mid) ->
 Effects mid out -> Ready out.
Proof.
 intros Start Sync Effect.
 destruct (SourceParallelRuntimeControlledStopSync.stopped T.Value 0 _ _ Sync) as [Full _].
 destruct Effect as [Trace [[Good _] _]].
 split;[exact Good|].
 assert (Same:stop out=stop (SS.common mid)).
 { rewrite (CT.frame T.Value _ _ Trace). reflexivity. }
 rewrite Same. split;[exact Full|].
 destruct Sync as [flagged [Flag Notify]].
 destruct (SourceParallelRuntimeControlledStopNotify.frame T.Value 0 _ _ Notify)
   as [_ [Unchanged _]].
 rewrite Unchanged.
 destruct Flag as [[events [old Exchange]] _].
 assert (Swap:SourceTypedRefSwapCall.Call bool unit 0 true
   (stop before) events (stop flagged) old).
 { pose proof (SourceTypedRefSwapFinishControl.returned bool unit 0 true _ _ _ _ Exchange)
     as Answer.
   destruct Exchange as (start & ready & prefix & Invoke & Steps & Pending & Last & Events).
   subst events. exists start. split;[exact Invoke|split;[|exact Answer]].
   eapply Tick.append;[exact Steps|eapply Tick.more;[exact Last|constructor]]. }
 intro actor. apply (SourceTypedRefSwapObservers.complete bool unit 0 true _ _ _ _ Swap).
 rewrite Start. left. reflexivity.
Qed.

Definition Frame before after :=
 C.caller T.Value after=C.caller T.Value before /\
 C.live T.Value after=C.live T.Value before /\
 C.self T.Value after=C.self T.Value before /\
 C.counters T.Value after=C.counters T.Value before.

Lemma stopped_read before actor :
 Ready before -> exists after,
 StopRead.Call T.Value actor before after true /\ Ready after /\ Frame before after.
Proof.
 intros (Good & Full & Available).
 destruct (SourceTypedRefOccupiedGet.complete bool unit actor (stop before)
   true Good Full (Available actor)) as (events & raw & Read & Bound & Valid & Cell & Back & Others).
 exists (SourceParallelRuntimeReferences.stop_changed T.Value before raw).
 split;[split;[exists events;exact Read|reflexivity]|].
 split;[|repeat split;reflexivity].
 split;[exact Valid|split;[exact Cell|]].
 intro other. change (G.Available bool unit other raw).
 destruct (Nat.eq_dec other actor) as [->|Different];[exact Back|].
 unfold G.Available. rewrite Others by exact Different. exact (Available other).
Qed.

Definition birth sharedId noMark i := O.origin i O.Dedicated (O.worker sharedId noMark i).
Definition initial sharedId noMark i :=
 T.Working (birth sharedId noMark i) (Datatypes.S i) (T.Loop SourceStats.empty None 0 0).
Definition created i := T.Created i (Datatypes.S i) i.
Definition waited i := E.Waited i (inr SourceStats.empty).
Definition search := [NC.ReadStop true].

Lemma ordered_seq sharedId noMark n : forall first,
 O.ordered sharedId noMark first (seq first n)=map (birth sharedId noMark) (seq first n).
Proof.
 induction n as [|n IH];intro first;[reflexivity|].
 cbn [seq O.ordered map]. rewrite IH. reflexivity.
Qed.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool) (ledger:O.Ledger).
Local Notation tasks := (T.Runs mode fuel pins ds hash parts base gate jobs sharedId ledger).
Local Notation step := (T.Step mode fuel pins ds hash parts base gate jobs sharedId ledger).
Local Notation effects := (@TE.Runs mode fuel pins ds hash parts base gate jobs sharedId ledger 0 unit).
Local Notation fresh := (initial sharedId noMark).
Local Notation origin := (birth sharedId noMark).

Lemma allocate runtime handles :
 NoDup handles ->
 (forall i,In i handles -> In (origin i) ledger) ->
 forall table:T.Table,(forall i,In i handles -> table i=None) ->
 exists final,
 tasks (T.state runtime table) (map created handles) (T.state runtime final) /\
 (forall i,In i handles -> final i=Some (fresh i)) /\
 (forall i,~In i handles -> final i=table i).
Proof.
 intro Unique. induction Unique as [|h rest Fresh Unique IH];intros Member table Empty.
 - exists table. split;[constructor|split;[intros i Absurd;contradiction|intros;reflexivity]].
 - assert (Vacant:forall i,In i rest -> T.put table h (fresh h) i=None).
   { intros i InRest. rewrite T.put_other.
     - apply Empty. right. exact InRest.
     - intro Eq;subst i;contradiction. }
   destruct (IH (fun i InRest=>Member i (or_intror InRest)) _ Vacant)
     as (final & Steps & Has & Same).
   exists final. split.
   + cbn [map]. eapply T.more with (middle:=T.state runtime (T.put table h (fresh h))).
     * unfold created,initial,birth.
       eapply T.create;[apply Member|apply Empty];left;reflexivity.
     * exact Steps.
   + split.
     * intros i [Eq|InRest].
       -- subst i. rewrite Same by exact Fresh. apply T.put_same.
       -- exact (Has i InRest).
     * intros i Absent. rewrite Same.
       -- apply T.put_other. intro Eq;subst i;apply Absent;left;reflexivity.
       -- intro InRest;apply Absent;right;exact InRest.
Qed.

Lemma round owner lane before after :
 StopRead.Call T.Value owner before after true ->
 T.Round mode fuel pins ds hash parts base gate jobs owner lane noMark
   (T.Loop SourceStats.empty None 0 0) before (WS.events None search)
   (T.Returning SourceStats.empty 0 0) after.
Proof.
 intro Call. eapply T.returning with (search:=search).
 apply WS.searched.
 eapply SourceParallelReadNextReadyProgram.more with
   (first:=search) (last:=[]) (next:=after) (middle:=NC.mkState 0 0 (NC.Returned None)).
 - apply SourceParallelReadNextReadyProgram.cursor.
   apply SourceParallelRuntimeNextReadyCursor.finished.
   exists after,true. split;[exact Call|split;[reflexivity|split;reflexivity]].
 - constructor.
Qed.

Lemma wait handles : NoDup handles ->
 forall before,Ready (T.runtime before) ->
 (forall i,In i handles -> T.tasks before i=Some (fresh i)) ->
 exists after,
 effects (Dn.drain handles) before (map waited handles) after tt /\
 Ready (T.runtime after) /\ Frame (T.runtime before) (T.runtime after) /\
 forall i,In i handles ->
   T.tasks after i=Some (T.Completed (origin i) (inr SourceStats.empty)).
Proof.
 intro Unique. induction Unique as [|h rest Fresh Unique IH];intros before Good Has.
 - exists before. split;[constructor|split;[exact Good|]].
   split;[repeat split;reflexivity|intros i Absurd;contradiction].
 - destruct (stopped_read _ (Datatypes.S h) Good)
     as (runtime & Read & ReadyNow & Preserve).
   set (returning:=T.Working (origin h) (Datatypes.S h)
     (T.Returning SourceStats.empty 0 0)).
   set (returned:=T.updated before h returning runtime).
   set (cell:=T.Completed (origin h) (inr SourceStats.empty)).
   set (published:=T.updated returned h cell runtime).
   assert (Advance:step before (T.Advanced h (WS.events None search)) returned).
   { unfold returned,returning. eapply T.advance.
     - exact (Has h (or_introl eq_refl)).
     - exact (round (Datatypes.S h) h _ _ Read). }
   assert (Publish:step returned (T.Published h SourceStats.empty) published).
   { unfold published,cell.
     eapply T.publish with (owner:=Datatypes.S h) (low:=0) (high:=0).
     unfold returned. cbn [T.updated T.tasks]. apply T.put_same. }
   assert (Completed:T.tasks published h=Some cell).
   { unfold published. cbn [T.updated T.tasks]. apply T.put_same. }
   assert (Still:forall i,In i rest -> T.tasks published i=Some (fresh i)).
   { intros i InRest. assert (Different:i<>h) by (intro Eq;subst i;contradiction).
     unfold published,returned. cbn [T.updated T.tasks].
     rewrite !T.put_other by exact Different. apply Has. right. exact InRest. }
   destruct (IH published ReadyNow Still) as (after & Tail & ReadyEnd & FrameEnd & Replies).
   exists after. split.
   + eapply TE.progress;[exact Advance|]. eapply TE.progress;[exact Publish|].
     cbn [Dn.drain map waited]. eapply TE.wait_stored;[exact Completed|exact Tail].
   + split;[exact ReadyEnd|split].
     * destruct Preserve as (C1 & L1 & S1 & N1).
       destruct FrameEnd as (C2 & L2 & S2 & N2).
       exact (conj (eq_trans C2 C1) (conj (eq_trans L2 L1)
         (conj (eq_trans S2 S1) (eq_trans N2 N1)))).
     * intros i [Eq|InRest];[subst i|exact (Replies i InRest)].
       eapply TE.completed;[exact Tail|exact Completed].
Qed.

(** Common runtime progress by Main occurs between allocation and the
    first worker observation. No task-table entry changes in that gap. *)
Theorem drain start stopped :
 ledger=O.ordered sharedId noMark 0 (seq 0 jobs) ->
 Ready stopped ->
 exists table after,
 tasks (T.empty start) (map created (seq 0 jobs)) (T.state start table) /\
 (forall i,In i (seq 0 jobs) -> table i=Some (fresh i)) /\
 effects (Dn.drain (seq 0 jobs)) (T.state stopped table)
   (map waited (seq 0 jobs)) after tt /\
 Ready (T.runtime after) /\ Frame stopped (T.runtime after) /\
 forall i,In i (seq 0 jobs) ->
   T.tasks after i=Some (T.Completed (origin i) (inr SourceStats.empty)).
Proof.
 intros Ordered Good.
 assert (Member:forall i,In i (seq 0 jobs) -> In (origin i) ledger).
 { rewrite Ordered,ordered_seq. intros i At. apply in_map. exact At. }
 destruct (allocate start _ (seq_NoDup jobs 0) Member (fun _=>None)
   (fun _ _=>eq_refl)) as (table & Create & Has & Other).
 destruct (wait _ (seq_NoDup jobs 0) (T.state stopped table) Good Has)
   as [after Invoke].
 exists table,after. exact (conj Create (conj Has Invoke)).
Qed.
End Program.
End SourceParallelWorkerStopDrain.
Print Assumptions SourceParallelWorkerStopDrain.ready_after_stop.
Print Assumptions SourceParallelWorkerStopDrain.drain.
