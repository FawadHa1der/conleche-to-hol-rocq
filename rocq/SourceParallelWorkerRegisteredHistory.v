(** Work with any initialized claim schedule, then any refined worker
    schedule. Registration is a real swap on the entry drain reference.
    Its continuation ranges over actual shutdown histories from the
    registered task table. Main's intervening computation must preserve
    the caller and stop reference. No worker is required to remain at its
    initial PC. Only the final drain requires loop or return boundaries. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats SourceLiveCommands
 SourceParallelWorkerClaimMachine SourceParallelWorkerClaimAllocation
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopSuffixInvariant SourceParallelWorkerStopCleanup
 SourceParallelWorkerStopCaller SourceParallelWorkerStopDrain
 SourceParallelWorkerControlProjection SourceParallelRefinedNotificationTransport
 SourceParallelRefinedStopInvariant
 SourceParallelInstallTaskOrigins SourceParallelInstallSpawnPrefix
 SourceParallelWorkerTaskStore SourceParallelStoredTaskEffects SourceParallelTaskReport
 SourceParallelTaskRegistration SourceParallelTaskEffects
 SourceParallelRuntimeCleanupTrace SourceParallelRuntimeCleanupWalk SourceParallelRuntimeControlledStopRead
 SourceParallelReadWorkerSelection SourceParallelReadNextReadyProgram
 SourceParallelRuntimeNextReadyCursor SourceSchedulerWorkerTrace
 SourceSchedulerNextReadyControl SourceTypedRefGetCall SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerRegisteredHistory.

(** Allocation.Ordered identifies the ledger. The converse direction
    (each registered handle has an actual worker) needs coverage too. *)
Definition Covered s:=forall i,In i (SourceParallelInstallSpawnPrefix.taskList (SourceParallelWorkerClaimMachine.mainPC s)) ->
 exists task,SourceParallelWorkerClaimMachine.workers s (Datatypes.S i)=Some task.

Lemma update s actor task runtime :
 Covered s -> Covered (SourceParallelWorkerClaimMachine.updated s actor task runtime).
Proof.
 intros Before i At. cbn [SourceParallelWorkerClaimMachine.updated SourceParallelWorkerClaimMachine.workers].
 destruct (Nat.eq_dec (Datatypes.S i) actor) as [->|Different].
 - exists task. apply SourceParallelWorkerClaimMachine.put_same.
 - rewrite SourceParallelWorkerClaimMachine.put_other by exact Different. exact (Before i At).
Qed.

Definition NoBirth (before after:nat->option SourceParallelWorkerRefinedFoundation.Task):=
 forall actor,before actor=None -> after actor=None.

Lemma refined_none s actor out :
 SourceParallelWorkerRefinedFoundation.Step s actor out -> NoBirth (SourceParallelWorkerRefinedFoundation.tasks s) (SourceParallelWorkerRefinedFoundation.tasks out).
Proof.
 intros Step i Empty. destruct (SourceParallelWorkerStopSuffixInvariant.worker_selected _ _ _ Step) as [task At].
 rewrite (SourceParallelWorkerRefinedFoundation.step_other _ _ _ Step i);[exact Empty|].
 intro Same. subst i. congruence.
Qed.

Lemma refined_frame s actors out : SourceParallelWorkerRefinedFoundation.Runs s actors out ->
 SourceParallelWorkerRefinedFoundation.origins out=SourceParallelWorkerRefinedFoundation.origins s /\ SourceParallelWorkerRefinedFoundation.mainPC out=SourceParallelWorkerRefinedFoundation.mainPC s /\
 NoBirth (SourceParallelWorkerRefinedFoundation.tasks s) (SourceParallelWorkerRefinedFoundation.tasks out).
Proof.
 intro Run. induction Run as [s|s actor mid actors out Head Tail IH].
 - split;[reflexivity|split;[reflexivity|intros i Empty;exact Empty]].
 - destruct (SourceParallelWorkerRefinedFoundation.step_resources _ _ _ Head) as [Ledger [_ Main]].
   destruct IH as [Ledger' [Main' NoneLater]].
   split;[exact (eq_trans Ledger' Ledger)|split;[exact (eq_trans Main' Main)|]].
   intros i Empty. apply NoneLater. exact (refined_none _ _ _ Head i Empty).
Qed.

Lemma stop_none s actor out : SourceParallelWorkerStopSuffix.Step s actor out -> NoBirth (SourceParallelWorkerStopSuffix.tasks s) (SourceParallelWorkerStopSuffix.tasks out).
Proof.
 intro Step. destruct Step as [s raw At Invoke|s raw At Tick|s raw old At Tick|
   s raw At Call|s raw At Call|s raw At Call|s At|s actor out Nonzero Run];
   intros i Empty;try exact Empty.
 - change (option_map SourceParallelRefinedNotificationTransport.wake_task
     (SourceParallelWorkerStopSuffix.tasks s i)=None). rewrite Empty. reflexivity.
 - exact (refined_none _ _ _ Run i Empty).
Qed.

Lemma stop_frame s actors out : SourceParallelWorkerStopSuffix.Runs s actors out ->
 SourceParallelWorkerStopSuffix.origins out=SourceParallelWorkerStopSuffix.origins s /\ SourceParallelWorkerStopSuffix.drainRef out=SourceParallelWorkerStopSuffix.drainRef s /\
 NoBirth (SourceParallelWorkerStopSuffix.tasks s) (SourceParallelWorkerStopSuffix.tasks out).
Proof.
 intro Run. induction Run as [s|s actor mid actors out Head Tail IH].
 - split;[reflexivity|split;[reflexivity|intros i Empty;exact Empty]].
 - destruct (SourceParallelWorkerStopSuffix.step_resources _ _ _ Head) as (_ & _ & Ledger & Drain & _).
   destruct IH as [Ledger' [Drain' NoneLater]].
   split;[exact (eq_trans Ledger' Ledger)|split;[exact (eq_trans Drain' Drain)|]].
   intros i Empty. apply NoneLater. exact (stop_none _ _ _ Head i Empty).
Qed.

Lemma retain n a log b actor birth pc :
 SourceParallelWorkerControlProjection.Aligned n a log b -> a actor=Some (SourceParallelWorkerRefinedFoundation.task birth pc) ->
 exists last,b actor=Some (SourceParallelWorkerRefinedFoundation.task birth last).
Proof.
 intros Aligned At. specialize (Aligned actor). rewrite At in Aligned.
 destruct (b actor) as [[actual last]|];[|exact (False_rect _ Aligned)].
 assert (Same:actual=birth) by exact (proj1 Aligned).
 subst actual. exists last. reflexivity.
Qed.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool).
Local Notation lanes := (seq 0 jobs).
Local Notation origin := (SourceParallelWorkerStopDrain.birth sharedId noMark).
Local Notation first := (SourceParallelWorkerClaimMachine.Step ds hash base gate jobs sharedId noMark).
Local Notation claims := (SourceParallelWorkerClaimMachine.Runs ds hash base gate jobs sharedId noMark).
Local Notation steps := (SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts base gate jobs 0 sharedId noMark).
Local Notation control := (SourceSchedulerWorkerTrace.Runs SourceStats.WStats (length ds)).
Local Notation store := (SourceParallelWorkerTaskStore.Runs mode fuel pins ds hash parts base gate jobs sharedId).

Definition Complete s:=match SourceParallelWorkerClaimMachine.mainPC s with
 |SourceParallelInstallSpawnPrefix.RegisterDrain _ handles=>handles=lanes
 |_=>True end.

Lemma creation_step s actor out :
 first s actor out -> SourceParallelWorkerClaimAllocation.Ordered sharedId noMark s ->
 Complete s /\ Covered s -> Complete out /\ Covered out.
Proof.
 intro Step. destruct Step;intros Ordered [Size Filled];
   try solve [split;[exact Size|apply update;exact Filled]].
 - split;[exact I|intros i Empty;contradiction].
 - split;[exact I|]. intros i At. cbn [SourceParallelWorkerClaimMachine.mainPC SourceParallelInstallSpawnPrefix.taskList] in At.
   cbn [SourceParallelWorkerClaimMachine.workers]. destruct (Nat.eq_dec i lane) as [->|Different].
   + eexists. apply SourceParallelWorkerClaimMachine.put_same.
   + rewrite SourceParallelWorkerClaimMachine.put_other by congruence. apply Filled. rewrite H.
     apply in_app_or in At. destruct At as [InOld|[Same|Empty]];
       [exact InOld|congruence|contradiction].
 - unfold SourceParallelWorkerClaimAllocation.Ordered in Ordered. rewrite H in Ordered.
   unfold Covered in Filled. rewrite H in Filled. exact (conj (proj2 Ordered) Filled).
Qed.

Lemma claimed s actors out :
 claims s actors out -> SourceParallelWorkerClaimAllocation.Ordered sharedId noMark s ->
 Complete s /\ Covered s -> Complete out /\ Covered out.
Proof.
 intro Run. induction Run as [s|s actor mid actors out Head Tail IH];intros Ordered Before.
 - exact Before.
 - apply IH.
   + exact (SourceParallelWorkerClaimAllocation.ordered_step ds hash base gate jobs sharedId noMark _ _ _ Head Ordered).
   + exact (creation_step _ _ _ Head Ordered Before).
Qed.

Section Entry.
Variables (stride:nat) (programs:nat->SourceLiveCommands.Program SourceParallelWorkerClaimMachine.Value)
 (prior:list nat) (old:SourceParallelWorkerClaimMachine.State) (later:list nat) (entry:SourceParallelWorkerRefinedFoundation.State)
 (tStart:nat) (handles:list nat).
Local Notation start := (SourceParallelWorkerClaimMachine.initial ds hash base gate jobs stride programs).
Local Notation incoming := (SourceParallelWorkerStopCaller.incoming entry tStart handles).

Definition Register written :=
 exists writes,
 steps (SourceParallelInstallSpawnPrefix.state (SourceParallelWorkerRefinedFoundation.common entry) (SourceParallelWorkerRefinedFoundation.origins entry) (SourceParallelWorkerRefinedFoundation.drainRef entry) (SourceParallelWorkerRefinedFoundation.mainPC entry))
   [SourceParallelInstallSpawnPrefix.DrainStored handles writes;SourceParallelInstallSpawnPrefix.CountersAllocated]
   (SourceParallelInstallSpawnPrefix.state (SourceParallelInstallSpawnPrefix.countersNew (SourceParallelWorkerRefinedFoundation.common entry)) (SourceParallelWorkerRefinedFoundation.origins entry) written
     (SourceParallelInstallSpawnPrefix.CommitReady tStart handles)) /\
 length writes<=3 /\ SourceTypedRefProtocol.cell written=Some (SourceParallelTaskReport.drain handles).

Definition History committed cleanup site actors mid log :=
 exists early refined shutdown table ticks reference,
 SourceParallelWorkerControlProjection.Capture first SourceParallelWorkerControlProjection.old start prior early old /\
 SourceParallelWorkerControlProjection.Capture SourceParallelWorkerRefinedFoundation.Step SourceParallelWorkerRefinedFoundation.tasks (SourceParallelWorkerRefinedFoundation.embed old) later refined entry /\
 SourceParallelWorkerControlProjection.Capture SourceParallelWorkerStopSuffix.Step SourceParallelWorkerStopSuffix.tasks
   (incoming (SourceParallelWorkerStopSuffix.drainRef mid) committed cleanup site) actors shutdown mid /\
 log=SourceParallelWorkerControlProjection.plus (SourceParallelWorkerControlProjection.plus early refined) shutdown /\
 SourceParallelWorkerStopSuffix.origins mid=SourceParallelWorkerRefinedFoundation.origins entry /\
 SourceTypedRefGetCall.Call SourceParallelTaskRegistration.Drain unit 0 (SourceParallelWorkerStopSuffix.drainRef mid) ticks reference (SourceParallelTaskReport.drain handles) /\
 length ticks<=3 /\
 store (SourceParallelWorkerStopSuffix.origins mid) (SourceParallelWorkerTaskStore.empty (SourceParallelWorkerClaimMachine.common start))
   (map SourceParallelWorkerStopDrain.created handles) (SourceParallelWorkerTaskStore.state (SourceParallelWorkerClaimMachine.common start) table) /\
 (forall i,~In i handles -> table i=None /\ SourceParallelWorkerStopSuffix.tasks mid (Datatypes.S i)=None) /\
 (forall i,In i handles ->
   table i=Some (SourceParallelWorkerStopDrain.initial sharedId noMark i) /\
   exists pc,SourceParallelWorkerStopSuffix.tasks mid (Datatypes.S i)=Some (SourceParallelWorkerRefinedFoundation.task (origin i) pc) /\
     control (SourceParallelWorkerControlProjection.initial (origin i)) (log (Datatypes.S i)) (SourceParallelWorkerControlProjection.control (length ds) pc)).

Theorem registered :
 claims start prior old -> SourceParallelWorkerRefinedFoundation.Runs (SourceParallelWorkerRefinedFoundation.embed old) later entry ->
 SourceParallelWorkerRefinedFoundation.mainPC entry=SourceParallelInstallSpawnPrefix.RegisterDrain tStart handles ->
 handles=lanes /\ SourceParallelWorkerRefinedFoundation.origins entry=SourceParallelInstallTaskOrigins.ordered sharedId noMark 0 handles /\
 exists written,Register written /\
 forall committed cleanup site actors mid,
 SourceParallelWorkerStopCaller.Frame (SourceParallelWorkerRefinedFoundation.common entry) committed ->
 SourceParallelWorkerStopSuffix.Runs (incoming written committed cleanup site) actors mid ->
 SourceParallelWorkerStopSuffix.drainRef mid=written /\ SourceParallelWorkerStopSuffix.Valid hash base gate ds jobs mid /\
 exists log,History committed cleanup site actors mid log.
Proof.
 intros Prefix Later Phase.
 destruct (refined_frame _ _ _ Later) as (Ledger & Main & NoNew).
 assert (Done:SourceParallelWorkerClaimMachine.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart handles)
   by exact (eq_trans (eq_sym Main) Phase).
 destruct (claimed _ _ _ Prefix (conj eq_refl I)
   (conj I ltac:(intros i Empty;contradiction))) as [Size Filled].
 unfold Complete in Size. rewrite Done in Size. change (handles=lanes) in Size.
 unfold Covered in Filled. rewrite Done in Filled.
 destruct (SourceParallelWorkerClaimAllocation.reachable_ordered ds hash base gate jobs sharedId noMark
   stride programs prior old Prefix) as [Ordered _].
 rewrite Done in Ordered.
 assert (Origins:SourceParallelWorkerRefinedFoundation.origins entry=SourceParallelInstallTaskOrigins.ordered sharedId noMark 0 handles)
   by exact (eq_trans Ledger Ordered).
 split;[exact Size|split;[exact Origins|]].
 assert (Drain:SourceParallelWorkerRefinedFoundation.drainRef entry=SourceTypedRefProtocol.initial (SourceParallelTaskEffects.Return tt)).
 { rewrite (SourceParallelWorkerStopCaller.refined_drain _ _ _ Later).
   exact (SourceParallelWorkerStopCaller.claim_drain _ _ _ _ _ _ _ _ _ _ Prefix). }
 destruct (SourceParallelTaskRegistration.store_read SourceParallelTaskRegistration.Drain 0 (SourceParallelTaskEffects.Return tt) (SourceParallelTaskReport.drain handles) (SourceParallelWorkerRefinedFoundation.drainRef entry)
   ltac:(rewrite Drain;apply SourceTypedRefProtocol.initial_good) ltac:(rewrite Drain;left;reflexivity))
   as (writes & written & previous & ticks & reference & Swap & Cell & Read &
     Good & Full & WriteBound & ReadBound).
 exists written. split.
 - exists writes. split;[|exact (conj WriteBound Cell)].
   rewrite Phase. eapply SourceParallelInstallSpawnPrefix.more;[eapply SourceParallelInstallSpawnPrefix.register;exact Swap|].
   eapply SourceParallelInstallSpawnPrefix.more;[apply SourceParallelInstallSpawnPrefix.allocate|constructor].
 - intros committed cleanup site actors mid Frame Stop.
   pose proof (SourceParallelWorkerStopSuffixInvariant.initialized_entry_fit mode fuel pins ds hash parts base gate jobs sharedId
     noMark stride programs prior old later entry cleanup site Prefix Later) as Entry.
   destruct (SourceParallelWorkerStopCaller.transport hash base gate ds jobs entry tStart handles written committed
     cleanup site Frame Entry) as [Begin _].
   destruct (stop_frame _ _ _ Stop) as (Final & Kept & NoExtra).
   change (SourceParallelWorkerStopSuffix.drainRef mid=written) in Kept.
   change (SourceParallelWorkerStopSuffix.origins mid=SourceParallelWorkerRefinedFoundation.origins entry) in Final.
   split;[exact Kept|split;[exact (SourceParallelWorkerStopSuffixInvariant.preserved _ _ _ _ _ _ _ _ Stop Begin)|]].
   destruct (SourceParallelWorkerControlProjection.old_trace ds hash base gate jobs sharedId noMark _ _ _ Prefix
     ltac:(intro observer;reflexivity)) as (early & Spawn & Earlier).
   destruct (SourceParallelWorkerControlProjection.refined_trace (length ds) _ _ _ Later) as (refined & Worker & During).
   destruct (SourceParallelWorkerControlProjection.stop_trace (length ds) _ _ _ Stop) as (shutdown & Suffix & Last).
   pose proof (SourceParallelWorkerControlProjection.chain (length ds) (SourceParallelWorkerControlProjection.old old) (SourceParallelWorkerRefinedFoundation.tasks entry) (SourceParallelWorkerStopSuffix.tasks mid)
     _ _ During Last) as Keep.
   pose proof (SourceParallelWorkerControlProjection.chain (length ds) (SourceParallelWorkerControlProjection.old start) (SourceParallelWorkerRefinedFoundation.tasks entry) (SourceParallelWorkerStopSuffix.tasks mid) _ _
     (SourceParallelWorkerControlProjection.chain (length ds) (SourceParallelWorkerControlProjection.old start) (SourceParallelWorkerControlProjection.old old) (SourceParallelWorkerRefinedFoundation.tasks entry) _ _ Earlier During)
     Last) as All.
   assert (Unique:NoDup handles) by (rewrite Size;apply seq_NoDup).
   assert (Member:forall i,In i handles -> In (origin i) (SourceParallelWorkerStopSuffix.origins mid)).
   { rewrite Final,Origins,Size,SourceParallelWorkerStopDrain.ordered_seq. intros i At. apply in_map. exact At. }
   destruct (SourceParallelWorkerStopDrain.allocate mode fuel pins ds hash parts base gate jobs sharedId noMark
     (SourceParallelWorkerStopSuffix.origins mid) (SourceParallelWorkerClaimMachine.common start) handles Unique Member (fun _=>None)
     (fun _ _=>eq_refl)) as (table & Create & Has & Absent).
   pose proof (SourceParallelWorkerClaimAllocation.reachable_origin ds hash base gate jobs sharedId noMark
     stride programs prior old) as Owned.
   exists (SourceParallelWorkerControlProjection.plus (SourceParallelWorkerControlProjection.plus early refined) shutdown).
   exists early,refined,shutdown,table,ticks,reference.
   split;[exact Spawn|split;[exact Worker|split;[rewrite Kept;exact Suffix|]]].
   split;[reflexivity|split;[exact Final|split;[rewrite Kept;exact Read|]]].
   split;[exact ReadBound|split;[exact Create|split]].
   + intros i Outside. split;[apply Absent;exact Outside|].
     apply NoExtra. apply NoNew.
     change (option_map SourceParallelWorkerRefinedFoundation.embedded_task (SourceParallelWorkerClaimMachine.workers old (Datatypes.S i))=None).
     destruct (SourceParallelWorkerClaimMachine.workers old (Datatypes.S i)) as [task|] eqn:At;[|reflexivity].
     destruct (Owned _ _ Prefix At) as (lane & Actor & Birth & Recorded).
     injection Actor as Equal. subst lane. rewrite Birth,Ordered in Recorded.
     exfalso. apply Outside.
     pose proof (in_map SourceParallelInstallTaskOrigins.handle _ _ Recorded) as Present.
     change (In i (SourceParallelInstallTaskOrigins.handles (SourceParallelInstallTaskOrigins.ordered sharedId noMark 0 handles))) in Present.
     rewrite SourceParallelInstallTaskOrigins.ordered_handles in Present. exact Present.
   + intros i Inside. split;[exact (Has i Inside)|].
     destruct (Filled i Inside) as [[birth pc] At].
     destruct (Owned _ _ Prefix At) as (lane & Actor & Birth & _).
     injection Actor as Equal. subst lane. change (birth=origin i) in Birth. subst birth.
     destruct (retain _ _ _ _ (Datatypes.S i) (origin i) (SourceParallelWorkerRefinedFoundation.Legacy pc) Keep
       (SourceParallelWorkerRefinedFoundation.embedded_task_at old _ _ At))
       as [last Task].
     exists last. split;[exact Task|].
     specialize (All (Datatypes.S i)). rewrite Task in All. exact All.
Qed.
End Entry.

(** The two boundaries with no remaining installation or retained key.
    A worker that has returned never performs a second stop read. *)
Record Position:=position{
 needsRead:bool; timing:SourceStats.WStats; low:nat; high:nat}.
Definition returned p:=SourceParallelWorkerTaskStore.Returning (timing p) (low p) (high p).
Definition resume p:=if needsRead p then SourceParallelWorkerTaskStore.Loop (timing p) None (low p) (high p)
 else returned p.
Definition boundary p:=SourceParallelWorkerRefinedFoundation.Legacy (if needsRead p
 then SourceParallelWorkerClaimMachine.Loop (timing p) None (low p) (high p)
 else SourceParallelWorkerClaimMachine.Returning (timing p) (low p) (high p)).
Definition finish p:=if needsRead p then SourceParallelReadWorkerSelection.events None SourceParallelWorkerStopDrain.search else [].

Lemma finish_control p :
 control (SourceParallelWorkerControlProjection.control (length ds) (boundary p)) (finish p) (SourceParallelWorkerTaskStore.control (returned p)).
Proof.
 destruct p as [[|] stats lo hi].
 - unfold finish. cbn [needsRead SourceParallelReadWorkerSelection.events SourceParallelWorkerStopDrain.search map].
   eapply SourceSchedulerWorkerTrace.more;[reflexivity|]. eapply SourceSchedulerWorkerTrace.more;[reflexivity|constructor].
 - apply SourceSchedulerWorkerTrace.done.
Qed.

Lemma return_round i stats lo hi before after :
 SourceParallelRuntimeControlledStopRead.Call SourceParallelWorkerTaskStore.Value (Datatypes.S i) before after true ->
 SourceParallelWorkerTaskStore.Round mode fuel pins ds hash parts base gate jobs (Datatypes.S i) i noMark
   (SourceParallelWorkerTaskStore.Loop stats None lo hi) before (SourceParallelReadWorkerSelection.events None SourceParallelWorkerStopDrain.search)
   (SourceParallelWorkerTaskStore.Returning stats lo hi) after.
Proof.
 intro Read. eapply SourceParallelWorkerTaskStore.returning with (search:=SourceParallelWorkerStopDrain.search). apply SourceParallelReadWorkerSelection.searched.
 eapply SourceParallelReadNextReadyProgram.more with
   (first:=SourceParallelWorkerStopDrain.search) (last:=[]) (next:=after) (middle:=SourceSchedulerNextReadyControl.mkState lo hi (SourceSchedulerNextReadyControl.Returned None)).
 - apply SourceParallelReadNextReadyProgram.cursor.
   apply SourceParallelRuntimeNextReadyCursor.finished.
   exists after,true. split;[exact Read|split;[reflexivity|split;reflexivity]].
 - constructor.
Qed.

Lemma no_holder raw :
 SourceTypedRefProtocol.Good true raw -> (forall actor,SourceTypedRefGetCall.Available bool unit actor raw) ->
 SourceTypedRefProtocol.cell raw=Some true.
Proof.
 intros Good Available. unfold SourceTypedRefProtocol.Good in Good. destruct (SourceTypedRefProtocol.cell raw) as [v|].
 - rewrite (proj1 Good). reflexivity.
 - destruct Good as (actor & Held & _).
   destruct (Available actor) as [Idle|[answer Back]];
     [rewrite Idle in Held|rewrite Back in Held];discriminate.
Qed.

Lemma ready mid out :
 SourceParallelWorkerStopSuffix.Valid hash base gate ds jobs mid -> SourceParallelWorkerStopCleanup.Cleanup mid out ->
 (forall i,SourceParallelRefinedStopInvariant.busy (SourceParallelWorkerStopSuffix.tasks mid) (Datatypes.S i)=false) ->
 SourceParallelWorkerStopDrain.Ready out.
Proof.
 intros Valid [Next Walk] Free.
 pose proof (SourceParallelWorkerStopSuffixInvariant.old_stop_projection hash base gate ds jobs mid Valid
   ltac:(rewrite Next;discriminate)) as Invariant.
 assert (Available:forall actor,SourceTypedRefGetCall.Available bool unit actor (SourceParallelWorkerStopSuffix.ref mid)).
 { intros [|i].
   - exact (SourceParallelWorkerStopSuffixInvariant.stop_available mid (proj1 (proj2 (proj2 Valid)))
       ltac:(rewrite Next;discriminate)).
   - specialize (Invariant (Datatypes.S i)).
     change (SourceParallelRefinedStopInvariant.Required (SourceParallelRefinedStopInvariant.busy (SourceParallelWorkerStopSuffix.tasks mid) (Datatypes.S i))
       (SourceParallelWorkerStopSuffix.ref mid) (Datatypes.S i)) in Invariant.
     rewrite Free in Invariant. exact Invariant. }
 pose proof (SourceParallelWorkerStopSuffixInvariant.stop_written mid (proj2 (proj2 (proj2 Valid)))
   ltac:(rewrite Next;discriminate) ltac:(rewrite Next;discriminate)) as Good.
 assert (Full:SourceParallelWorkerStopDrain.Ready (SourceParallelWorkerStopSuffix.common mid))
   by exact (conj Good (conj (no_holder _ Good Available) Available)).
 destruct (SourceParallelWorkerStopSuffix.resolveAll mid).
 - destruct Walk as [Stopped Actual].
   rewrite (SourceParallelRuntimeCleanupTrace.frame SourceParallelWorkerClaimMachine.Value _ _
     (SourceParallelRuntimeCleanupWalk.actual SourceParallelWorkerClaimMachine.Value 0 _ _ Stopped Actual)).
   exact Full.
 - rewrite Walk. exact Full.
Qed.

Section Wait.
Variable points:nat->Position.
Definition working i:=SourceParallelWorkerTaskStore.Working (origin i) (Datatypes.S i) (resume (points i)).
Definition reply i:SourceParallelTaskEffects.Reply:=inr (timing (points i)).
Definition waited i:=SourceParallelTaskEffects.Waited i (reply i).
Definition resumed mid : SourceParallelWorkerTaskStore.Table:=fun i=>
 match SourceParallelWorkerStopSuffix.tasks mid (Datatypes.S i) with
 |Some task=>Some (SourceParallelWorkerTaskStore.Working (SourceParallelWorkerRefinedFoundation.origin task) (Datatypes.S i) (resume (points i)))
 |None=>None end.

Local Notation effects := (fun ledger=>
 @SourceParallelStoredTaskEffects.Runs mode fuel pins ds hash parts base gate jobs sharedId ledger 0 unit).
Local Notation step := (SourceParallelWorkerTaskStore.Step mode fuel pins ds hash parts base gate jobs sharedId).

(** Only a Loop PC needs the returning round. In either case the caller
    gets the same publication continuation and a frame for other lanes. *)
Lemma return_one ledger before i :
 SourceParallelWorkerStopDrain.Ready (SourceParallelWorkerTaskStore.runtime before) -> SourceParallelWorkerTaskStore.tasks before i=Some (working i) ->
 exists next,
 SourceParallelWorkerStopDrain.Ready (SourceParallelWorkerTaskStore.runtime next) /\ SourceParallelWorkerStopDrain.Frame (SourceParallelWorkerTaskStore.runtime before) (SourceParallelWorkerTaskStore.runtime next) /\
 SourceParallelWorkerTaskStore.tasks next i=Some (SourceParallelWorkerTaskStore.Working (origin i) (Datatypes.S i) (returned (points i))) /\
 (forall j,j<>i->SourceParallelWorkerTaskStore.tasks next j=SourceParallelWorkerTaskStore.tasks before j) /\
 (forall program trace after,effects ledger program next trace after tt ->
   effects ledger program before trace after tt).
Proof.
 intros Ready At. unfold working,resume in At.
 destruct (needsRead (points i)).
 - destruct (SourceParallelWorkerStopDrain.stopped_read (SourceParallelWorkerTaskStore.runtime before) (Datatypes.S i) Ready) as (runtime & Read & Good & Frame).
   set (next:=SourceParallelWorkerTaskStore.updated before i
     (SourceParallelWorkerTaskStore.Working (origin i) (Datatypes.S i) (returned (points i))) runtime).
   assert (Advance:step ledger before (SourceParallelWorkerTaskStore.Advanced i (SourceParallelReadWorkerSelection.events None SourceParallelWorkerStopDrain.search)) next).
   { unfold next,returned. eapply SourceParallelWorkerTaskStore.advance.
     - exact At.
     - exact (return_round i (timing (points i)) (low (points i)) (high (points i)) _ _ Read). }
   exists next. split;[exact Good|split;[exact Frame|]].
   split;[unfold next;cbn [SourceParallelWorkerTaskStore.updated SourceParallelWorkerTaskStore.tasks];apply SourceParallelWorkerTaskStore.put_same|split].
   + intros j Different. unfold next. cbn [SourceParallelWorkerTaskStore.updated SourceParallelWorkerTaskStore.tasks]. apply SourceParallelWorkerTaskStore.put_other. exact Different.
   + intros program trace after Run. eapply SourceParallelStoredTaskEffects.progress;[exact Advance|exact Run].
 - exists before. split;[exact Ready|split;[repeat split;reflexivity|]].
   split;[exact At|split;[intros;reflexivity|intros;assumption]].
Qed.

Lemma wait ledger handles : NoDup handles -> forall before,
 SourceParallelWorkerStopDrain.Ready (SourceParallelWorkerTaskStore.runtime before) ->
 (forall i,In i handles -> SourceParallelWorkerTaskStore.tasks before i=Some (working i)) ->
 exists after,
 effects ledger (SourceParallelTaskReport.drain handles) before (map waited handles) after tt /\
 SourceParallelWorkerStopDrain.Ready (SourceParallelWorkerTaskStore.runtime after) /\ SourceParallelWorkerStopDrain.Frame (SourceParallelWorkerTaskStore.runtime before) (SourceParallelWorkerTaskStore.runtime after) /\
 forall i,In i handles -> SourceParallelWorkerTaskStore.tasks after i=Some (SourceParallelWorkerTaskStore.Completed (origin i) (reply i)).
Proof.
 intro Unique. induction Unique as [|h rest Fresh Unique IH];intros before Ready Has.
 - exists before. split;[constructor|split;[exact Ready|]].
   split;[repeat split;reflexivity|intros i Empty;contradiction].
 - destruct (return_one ledger before h Ready (Has h (or_introl eq_refl)))
     as (next & Valid & Frame & Returned & Other & Progress).
   set (cell:=SourceParallelWorkerTaskStore.Completed (origin h) (reply h)).
   set (published:=SourceParallelWorkerTaskStore.updated next h cell (SourceParallelWorkerTaskStore.runtime next)).
   assert (Publish:step ledger next (SourceParallelWorkerTaskStore.Published h (timing (points h))) published).
   { unfold published,cell,reply. eapply SourceParallelWorkerTaskStore.publish. exact Returned. }
   assert (Completed:SourceParallelWorkerTaskStore.tasks published h=Some cell).
   { unfold published. cbn [SourceParallelWorkerTaskStore.updated SourceParallelWorkerTaskStore.tasks]. apply SourceParallelWorkerTaskStore.put_same. }
   assert (Still:forall i,In i rest -> SourceParallelWorkerTaskStore.tasks published i=Some (working i)).
   { intros i At. assert (Different:i<>h) by (intro Same;subst i;contradiction).
     unfold published. cbn [SourceParallelWorkerTaskStore.updated SourceParallelWorkerTaskStore.tasks]. rewrite SourceParallelWorkerTaskStore.put_other,Other by exact Different.
     exact (Has _ (or_intror At)). }
   destruct (IH published Valid Still) as (after & Tail & Final & Last & Replies).
   exists after. split.
   + apply Progress. eapply SourceParallelStoredTaskEffects.progress;[exact Publish|].
     cbn [SourceParallelTaskReport.drain map waited]. eapply SourceParallelStoredTaskEffects.wait_stored;[exact Completed|exact Tail].
   + split;[exact Final|split].
     * destruct Frame as (C1 & L1 & S1 & N1).
       destruct Last as (C2 & L2 & S2 & N2).
       exact (conj (eq_trans C2 C1) (conj (eq_trans L2 L1)
         (conj (eq_trans S2 S1) (eq_trans N2 N1)))).
     * intros i [Same|At];[subst i|exact (Replies i At)].
       eapply SourceParallelStoredTaskEffects.completed;[exact Tail|exact Completed].
Qed.

(** The wait reads the closure on this shutdown trajectory, and each
    result extends its own previously captured workerLoop history. *)
Theorem drain stride programs prior old later entry tStart handles committed cleanup
 site actors mid log out :
 handles=lanes ->
 History stride programs prior old later entry tStart handles
   committed cleanup site actors mid log ->
 SourceParallelWorkerStopSuffix.Valid hash base gate ds jobs mid -> SourceParallelWorkerStopCleanup.Cleanup mid out ->
 (forall i,In i handles -> exists birth,
   SourceParallelWorkerStopSuffix.tasks mid (Datatypes.S i)=Some (SourceParallelWorkerRefinedFoundation.task birth (boundary (points i)))) ->
 exists ticks reference after,
 SourceTypedRefGetCall.Call SourceParallelTaskRegistration.Drain unit 0 (SourceParallelWorkerStopSuffix.drainRef mid) ticks reference (SourceParallelTaskReport.drain handles) /\
 length ticks<=3 /\
 effects (SourceParallelWorkerStopSuffix.origins mid) (SourceParallelTaskReport.drain handles) (SourceParallelWorkerTaskStore.state out (resumed mid))
   (map waited handles) after tt /\
 SourceParallelWorkerStopDrain.Ready (SourceParallelWorkerTaskStore.runtime after) /\ SourceParallelWorkerStopDrain.Frame out (SourceParallelWorkerTaskStore.runtime after) /\
 forall i,In i handles ->
   SourceParallelWorkerStopSuffix.tasks mid (Datatypes.S i)=Some (SourceParallelWorkerRefinedFoundation.task (origin i) (boundary (points i))) /\
   control (SourceParallelWorkerControlProjection.initial (origin i)) (log (Datatypes.S i)++finish (points i))
     (SourceParallelWorkerTaskStore.control (returned (points i))) /\
   SourceParallelWorkerTaskStore.tasks after i=Some (SourceParallelWorkerTaskStore.Completed (origin i) (reply i)).
Proof.
 intros Size HistoryNow Valid Walk Positions.
 destruct HistoryNow as (early & refined & shutdown & table & ticks & reference &
   _ & _ & _ & _ & _ & Read & Bound & _ & Absent & Present).
 assert (Fit:forall i,In i handles ->
   SourceParallelWorkerStopSuffix.tasks mid (Datatypes.S i)=Some (SourceParallelWorkerRefinedFoundation.task (origin i) (boundary (points i))) /\
   control (SourceParallelWorkerControlProjection.initial (origin i)) (log (Datatypes.S i))
     (SourceParallelWorkerControlProjection.control (length ds) (boundary (points i)))).
 { intros i At. destruct (Positions i At) as [birth Task].
   destruct (Present i At) as (_ & pc & Actual & Path).
   assert (Equal:pc=boundary (points i)) by congruence.
   subst pc. exact (conj Actual Path). }
 assert (Free:forall i,SourceParallelRefinedStopInvariant.busy (SourceParallelWorkerStopSuffix.tasks mid) (Datatypes.S i)=false).
 { intro i. unfold SourceParallelRefinedStopInvariant.busy. destruct (in_dec Nat.eq_dec i handles) as [Inside|Outside].
   - rewrite (proj1 (Fit i Inside)). unfold boundary. destruct (needsRead (points i));reflexivity.
   - rewrite (proj2 (Absent i Outside)). reflexivity. }
 assert (Has:forall i,In i handles ->
   SourceParallelWorkerTaskStore.tasks (SourceParallelWorkerTaskStore.state out (resumed mid)) i=Some (working i)).
 { intros i At. cbn [SourceParallelWorkerTaskStore.tasks]. unfold resumed. rewrite (proj1 (Fit i At)). reflexivity. }
 assert (Unique:NoDup handles) by (rewrite Size;apply seq_NoDup).
 destruct (wait (SourceParallelWorkerStopSuffix.origins mid) handles Unique (SourceParallelWorkerTaskStore.state out (resumed mid))
   (ready _ _ Valid Walk Free) Has) as (after & Drain & Ready & Frame & Completed).
 exists ticks,reference,after.
 split;[exact Read|split;[exact Bound|split;[exact Drain|]]].
 split;[exact Ready|split;[exact Frame|]].
 intros i At. destruct (Fit i At) as [Task Path].
 split;[exact Task|split;[|exact (Completed i At)]].
 eapply SourceSchedulerWorkerTrace.append;[exact Path|apply finish_control].
Qed.
End Wait.
End Program.
End SourceParallelWorkerRegisteredHistory.
Print Assumptions SourceParallelWorkerRegisteredHistory.registered
 SourceParallelWorkerRegisteredHistory.drain.
