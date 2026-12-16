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
Module W:=SourceParallelWorkerClaimMachine.
Module A:=SourceParallelWorkerClaimAllocation.
Module R:=SourceParallelWorkerRefinedFoundation.
Module O:=SourceParallelInstallTaskOrigins.
Module SC:=SourceParallelWorkerStopCaller.
Module SD:=SourceParallelWorkerStopDrain.
Module SS:=SourceParallelWorkerStopSuffix.
Module SI:=SourceParallelWorkerStopSuffixInvariant.
Module CL:=SourceParallelWorkerStopCleanup.
Module SP:=SourceParallelInstallSpawnPrefix.
Module P:=SourceParallelWorkerControlProjection.
Module S:=SourceParallelRefinedStopInvariant.
Module T:=SourceParallelWorkerTaskStore.
Module TE:=SourceParallelStoredTaskEffects.
Module E:=SourceParallelTaskEffects.
Module Dn:=SourceParallelTaskReport.
Module TR:=SourceParallelTaskRegistration.
Module WS:=SourceParallelReadWorkerSelection.
Module WT:=SourceSchedulerWorkerTrace.
Module NC:=SourceSchedulerNextReadyControl.
Module G:=SourceTypedRefGetCall.
Module Ref:=SourceTypedRefProtocol.

(** Allocation.Ordered identifies the ledger. The converse direction
    (each registered handle has an actual worker) needs coverage too. *)
Definition Covered s:=forall i,In i (SP.taskList (W.mainPC s)) ->
 exists task,W.workers s (Datatypes.S i)=Some task.

Lemma update s actor task runtime :
 Covered s -> Covered (W.updated s actor task runtime).
Proof.
 intros Before i At. cbn [W.updated W.workers].
 destruct (Nat.eq_dec (Datatypes.S i) actor) as [->|Different].
 - exists task. apply W.put_same.
 - rewrite W.put_other by exact Different. exact (Before i At).
Qed.

Definition NoBirth (before after:nat->option R.Task):=
 forall actor,before actor=None -> after actor=None.

Lemma refined_none s actor out :
 R.Step s actor out -> NoBirth (R.tasks s) (R.tasks out).
Proof.
 intros Step i Empty. destruct (SI.worker_selected _ _ _ Step) as [task At].
 rewrite (R.step_other _ _ _ Step i);[exact Empty|].
 intro Same. subst i. congruence.
Qed.

Lemma refined_frame s actors out : R.Runs s actors out ->
 R.origins out=R.origins s /\ R.mainPC out=R.mainPC s /\
 NoBirth (R.tasks s) (R.tasks out).
Proof.
 intro Run. induction Run as [s|s actor mid actors out Head Tail IH].
 - split;[reflexivity|split;[reflexivity|intros i Empty;exact Empty]].
 - destruct (R.step_resources _ _ _ Head) as [Ledger [_ Main]].
   destruct IH as [Ledger' [Main' NoneLater]].
   split;[exact (eq_trans Ledger' Ledger)|split;[exact (eq_trans Main' Main)|]].
   intros i Empty. apply NoneLater. exact (refined_none _ _ _ Head i Empty).
Qed.

Lemma stop_none s actor out : SS.Step s actor out -> NoBirth (SS.tasks s) (SS.tasks out).
Proof.
 intro Step. destruct Step as [s raw At Invoke|s raw At Tick|s raw old At Tick|
   s raw At Call|s raw At Call|s raw At Call|s At|s actor out Nonzero Run];
   intros i Empty;try exact Empty.
 - change (option_map SourceParallelRefinedNotificationTransport.wake_task
     (SS.tasks s i)=None). rewrite Empty. reflexivity.
 - exact (refined_none _ _ _ Run i Empty).
Qed.

Lemma stop_frame s actors out : SS.Runs s actors out ->
 SS.origins out=SS.origins s /\ SS.drainRef out=SS.drainRef s /\
 NoBirth (SS.tasks s) (SS.tasks out).
Proof.
 intro Run. induction Run as [s|s actor mid actors out Head Tail IH].
 - split;[reflexivity|split;[reflexivity|intros i Empty;exact Empty]].
 - destruct (SS.step_resources _ _ _ Head) as (_ & _ & Ledger & Drain & _).
   destruct IH as [Ledger' [Drain' NoneLater]].
   split;[exact (eq_trans Ledger' Ledger)|split;[exact (eq_trans Drain' Drain)|]].
   intros i Empty. apply NoneLater. exact (stop_none _ _ _ Head i Empty).
Qed.

Lemma retain n a log b actor birth pc :
 P.Aligned n a log b -> a actor=Some (R.task birth pc) ->
 exists last,b actor=Some (R.task birth last).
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
Local Notation origin := (SD.birth sharedId noMark).
Local Notation first := (W.Step ds hash base gate jobs sharedId noMark).
Local Notation claims := (W.Runs ds hash base gate jobs sharedId noMark).
Local Notation steps := (SP.Runs mode fuel pins ds hash parts base gate jobs 0 sharedId noMark).
Local Notation control := (WT.Runs SourceStats.WStats (length ds)).
Local Notation store := (T.Runs mode fuel pins ds hash parts base gate jobs sharedId).

Definition Complete s:=match W.mainPC s with
 |SP.RegisterDrain _ handles=>handles=lanes
 |_=>True end.

Lemma creation_step s actor out :
 first s actor out -> A.Ordered sharedId noMark s ->
 Complete s /\ Covered s -> Complete out /\ Covered out.
Proof.
 intro Step. destruct Step;intros Ordered [Size Filled];
   try solve [split;[exact Size|apply update;exact Filled]].
 - split;[exact I|intros i Empty;contradiction].
 - split;[exact I|]. intros i At. cbn [W.mainPC SP.taskList] in At.
   cbn [W.workers]. destruct (Nat.eq_dec i lane) as [->|Different].
   + eexists. apply W.put_same.
   + rewrite W.put_other by congruence. apply Filled. rewrite H.
     apply in_app_or in At. destruct At as [InOld|[Same|Empty]];
       [exact InOld|congruence|contradiction].
 - unfold A.Ordered in Ordered. rewrite H in Ordered.
   unfold Covered in Filled. rewrite H in Filled. exact (conj (proj2 Ordered) Filled).
Qed.

Lemma claimed s actors out :
 claims s actors out -> A.Ordered sharedId noMark s ->
 Complete s /\ Covered s -> Complete out /\ Covered out.
Proof.
 intro Run. induction Run as [s|s actor mid actors out Head Tail IH];intros Ordered Before.
 - exact Before.
 - apply IH.
   + exact (A.ordered_step ds hash base gate jobs sharedId noMark _ _ _ Head Ordered).
   + exact (creation_step _ _ _ Head Ordered Before).
Qed.

Section Entry.
Variables (stride:nat) (programs:nat->SourceLiveCommands.Program W.Value)
 (prior:list nat) (old:W.State) (later:list nat) (entry:R.State)
 (tStart:nat) (handles:list nat).
Local Notation start := (W.initial ds hash base gate jobs stride programs).
Local Notation incoming := (SC.incoming entry tStart handles).

Definition Register written :=
 exists writes,
 steps (SP.state (R.common entry) (R.origins entry) (R.drainRef entry) (R.mainPC entry))
   [SP.DrainStored handles writes;SP.CountersAllocated]
   (SP.state (SP.countersNew (R.common entry)) (R.origins entry) written
     (SP.CommitReady tStart handles)) /\
 length writes<=3 /\ Ref.cell written=Some (Dn.drain handles).

Definition History committed cleanup site actors mid log :=
 exists early refined shutdown table ticks reference,
 P.Capture first P.old start prior early old /\
 P.Capture R.Step R.tasks (R.embed old) later refined entry /\
 P.Capture SS.Step SS.tasks
   (incoming (SS.drainRef mid) committed cleanup site) actors shutdown mid /\
 log=P.plus (P.plus early refined) shutdown /\
 SS.origins mid=R.origins entry /\
 G.Call TR.Drain unit 0 (SS.drainRef mid) ticks reference (Dn.drain handles) /\
 length ticks<=3 /\
 store (SS.origins mid) (T.empty (W.common start))
   (map SD.created handles) (T.state (W.common start) table) /\
 (forall i,~In i handles -> table i=None /\ SS.tasks mid (Datatypes.S i)=None) /\
 (forall i,In i handles ->
   table i=Some (SD.initial sharedId noMark i) /\
   exists pc,SS.tasks mid (Datatypes.S i)=Some (R.task (origin i) pc) /\
     control (P.initial (origin i)) (log (Datatypes.S i)) (P.control (length ds) pc)).

Theorem registered :
 claims start prior old -> R.Runs (R.embed old) later entry ->
 R.mainPC entry=SP.RegisterDrain tStart handles ->
 handles=lanes /\ R.origins entry=O.ordered sharedId noMark 0 handles /\
 exists written,Register written /\
 forall committed cleanup site actors mid,
 SC.Frame (R.common entry) committed ->
 SS.Runs (incoming written committed cleanup site) actors mid ->
 SS.drainRef mid=written /\ SS.Valid hash base gate ds jobs mid /\
 exists log,History committed cleanup site actors mid log.
Proof.
 intros Prefix Later Phase.
 destruct (refined_frame _ _ _ Later) as (Ledger & Main & NoNew).
 assert (Done:W.mainPC old=SP.RegisterDrain tStart handles)
   by exact (eq_trans (eq_sym Main) Phase).
 destruct (claimed _ _ _ Prefix (conj eq_refl I)
   (conj I ltac:(intros i Empty;contradiction))) as [Size Filled].
 unfold Complete in Size. rewrite Done in Size. change (handles=lanes) in Size.
 unfold Covered in Filled. rewrite Done in Filled.
 destruct (A.reachable_ordered ds hash base gate jobs sharedId noMark
   stride programs prior old Prefix) as [Ordered _].
 rewrite Done in Ordered.
 assert (Origins:R.origins entry=O.ordered sharedId noMark 0 handles)
   by exact (eq_trans Ledger Ordered).
 split;[exact Size|split;[exact Origins|]].
 assert (Drain:R.drainRef entry=Ref.initial (E.Return tt)).
 { rewrite (SC.refined_drain _ _ _ Later).
   exact (SC.claim_drain _ _ _ _ _ _ _ _ _ _ Prefix). }
 destruct (TR.store_read TR.Drain 0 (E.Return tt) (Dn.drain handles) (R.drainRef entry)
   ltac:(rewrite Drain;apply Ref.initial_good) ltac:(rewrite Drain;left;reflexivity))
   as (writes & written & previous & ticks & reference & Swap & Cell & Read &
     Good & Full & WriteBound & ReadBound).
 exists written. split.
 - exists writes. split;[|exact (conj WriteBound Cell)].
   rewrite Phase. eapply SP.more;[eapply SP.register;exact Swap|].
   eapply SP.more;[apply SP.allocate|constructor].
 - intros committed cleanup site actors mid Frame Stop.
   pose proof (SI.initialized_entry_fit mode fuel pins ds hash parts base gate jobs sharedId
     noMark stride programs prior old later entry cleanup site Prefix Later) as Entry.
   destruct (SC.transport hash base gate ds jobs entry tStart handles written committed
     cleanup site Frame Entry) as [Begin _].
   destruct (stop_frame _ _ _ Stop) as (Final & Kept & NoExtra).
   change (SS.drainRef mid=written) in Kept.
   change (SS.origins mid=R.origins entry) in Final.
   split;[exact Kept|split;[exact (SI.preserved _ _ _ _ _ _ _ _ Stop Begin)|]].
   destruct (P.old_trace ds hash base gate jobs sharedId noMark _ _ _ Prefix
     ltac:(intro observer;reflexivity)) as (early & Spawn & Earlier).
   destruct (P.refined_trace (length ds) _ _ _ Later) as (refined & Worker & During).
   destruct (P.stop_trace (length ds) _ _ _ Stop) as (shutdown & Suffix & Last).
   pose proof (P.chain (length ds) (P.old old) (R.tasks entry) (SS.tasks mid)
     _ _ During Last) as Keep.
   pose proof (P.chain (length ds) (P.old start) (R.tasks entry) (SS.tasks mid) _ _
     (P.chain (length ds) (P.old start) (P.old old) (R.tasks entry) _ _ Earlier During)
     Last) as All.
   assert (Unique:NoDup handles) by (rewrite Size;apply seq_NoDup).
   assert (Member:forall i,In i handles -> In (origin i) (SS.origins mid)).
   { rewrite Final,Origins,Size,SD.ordered_seq. intros i At. apply in_map. exact At. }
   destruct (SD.allocate mode fuel pins ds hash parts base gate jobs sharedId noMark
     (SS.origins mid) (W.common start) handles Unique Member (fun _=>None)
     (fun _ _=>eq_refl)) as (table & Create & Has & Absent).
   pose proof (A.reachable_origin ds hash base gate jobs sharedId noMark
     stride programs prior old) as Owned.
   exists (P.plus (P.plus early refined) shutdown).
   exists early,refined,shutdown,table,ticks,reference.
   split;[exact Spawn|split;[exact Worker|split;[rewrite Kept;exact Suffix|]]].
   split;[reflexivity|split;[exact Final|split;[rewrite Kept;exact Read|]]].
   split;[exact ReadBound|split;[exact Create|split]].
   + intros i Outside. split;[apply Absent;exact Outside|].
     apply NoExtra. apply NoNew.
     change (option_map R.embedded_task (W.workers old (Datatypes.S i))=None).
     destruct (W.workers old (Datatypes.S i)) as [task|] eqn:At;[|reflexivity].
     destruct (Owned _ _ Prefix At) as (lane & Actor & Birth & Recorded).
     injection Actor as Equal. subst lane. rewrite Birth,Ordered in Recorded.
     exfalso. apply Outside.
     pose proof (in_map O.handle _ _ Recorded) as Present.
     change (In i (O.handles (O.ordered sharedId noMark 0 handles))) in Present.
     rewrite O.ordered_handles in Present. exact Present.
   + intros i Inside. split;[exact (Has i Inside)|].
     destruct (Filled i Inside) as [[birth pc] At].
     destruct (Owned _ _ Prefix At) as (lane & Actor & Birth & _).
     injection Actor as Equal. subst lane. change (birth=origin i) in Birth. subst birth.
     destruct (retain _ _ _ _ (Datatypes.S i) (origin i) (R.Legacy pc) Keep
       (R.embedded_task_at old _ _ At))
       as [last Task].
     exists last. split;[exact Task|].
     specialize (All (Datatypes.S i)). rewrite Task in All. exact All.
Qed.
End Entry.

(** The two boundaries with no remaining installation or retained key.
    A worker that has returned never performs a second stop read. *)
Record Position:=position{
 needsRead:bool; timing:SourceStats.WStats; low:nat; high:nat}.
Definition returned p:=T.Returning (timing p) (low p) (high p).
Definition resume p:=if needsRead p then T.Loop (timing p) None (low p) (high p)
 else returned p.
Definition boundary p:=R.Legacy (if needsRead p
 then W.Loop (timing p) None (low p) (high p)
 else W.Returning (timing p) (low p) (high p)).
Definition finish p:=if needsRead p then WS.events None SD.search else [].

Lemma finish_control p :
 control (P.control (length ds) (boundary p)) (finish p) (T.control (returned p)).
Proof.
 destruct p as [[|] stats lo hi].
 - unfold finish. cbn [needsRead WS.events SD.search map].
   eapply WT.more;[reflexivity|]. eapply WT.more;[reflexivity|constructor].
 - apply WT.done.
Qed.

Lemma return_round i stats lo hi before after :
 SourceParallelRuntimeControlledStopRead.Call T.Value (Datatypes.S i) before after true ->
 T.Round mode fuel pins ds hash parts base gate jobs (Datatypes.S i) i noMark
   (T.Loop stats None lo hi) before (WS.events None SD.search)
   (T.Returning stats lo hi) after.
Proof.
 intro Read. eapply T.returning with (search:=SD.search). apply WS.searched.
 eapply SourceParallelReadNextReadyProgram.more with
   (first:=SD.search) (last:=[]) (next:=after) (middle:=NC.mkState lo hi (NC.Returned None)).
 - apply SourceParallelReadNextReadyProgram.cursor.
   apply SourceParallelRuntimeNextReadyCursor.finished.
   exists after,true. split;[exact Read|split;[reflexivity|split;reflexivity]].
 - constructor.
Qed.

Lemma no_holder raw :
 Ref.Good true raw -> (forall actor,G.Available bool unit actor raw) ->
 Ref.cell raw=Some true.
Proof.
 intros Good Available. unfold Ref.Good in Good. destruct (Ref.cell raw) as [v|].
 - rewrite (proj1 Good). reflexivity.
 - destruct Good as (actor & Held & _).
   destruct (Available actor) as [Idle|[answer Back]];
     [rewrite Idle in Held|rewrite Back in Held];discriminate.
Qed.

Lemma ready mid out :
 SS.Valid hash base gate ds jobs mid -> CL.Cleanup mid out ->
 (forall i,S.busy (SS.tasks mid) (Datatypes.S i)=false) ->
 SD.Ready out.
Proof.
 intros Valid [Next Walk] Free.
 pose proof (SI.old_stop_projection hash base gate ds jobs mid Valid
   ltac:(rewrite Next;discriminate)) as Invariant.
 assert (Available:forall actor,G.Available bool unit actor (SS.ref mid)).
 { intros [|i].
   - exact (SI.stop_available mid (proj1 (proj2 (proj2 Valid)))
       ltac:(rewrite Next;discriminate)).
   - specialize (Invariant (Datatypes.S i)).
     change (S.Required (S.busy (SS.tasks mid) (Datatypes.S i))
       (SS.ref mid) (Datatypes.S i)) in Invariant.
     rewrite Free in Invariant. exact Invariant. }
 pose proof (SI.stop_written mid (proj2 (proj2 (proj2 Valid)))
   ltac:(rewrite Next;discriminate) ltac:(rewrite Next;discriminate)) as Good.
 assert (Full:SD.Ready (SS.common mid))
   by exact (conj Good (conj (no_holder _ Good Available) Available)).
 destruct (SS.resolveAll mid).
 - destruct Walk as [Stopped Actual].
   rewrite (SourceParallelRuntimeCleanupTrace.frame W.Value _ _
     (SourceParallelRuntimeCleanupWalk.actual W.Value 0 _ _ Stopped Actual)).
   exact Full.
 - rewrite Walk. exact Full.
Qed.

Section Wait.
Variable points:nat->Position.
Definition working i:=T.Working (origin i) (Datatypes.S i) (resume (points i)).
Definition reply i:E.Reply:=inr (timing (points i)).
Definition waited i:=E.Waited i (reply i).
Definition resumed mid : T.Table:=fun i=>
 match SS.tasks mid (Datatypes.S i) with
 |Some task=>Some (T.Working (R.origin task) (Datatypes.S i) (resume (points i)))
 |None=>None end.

Local Notation effects := (fun ledger=>
 @TE.Runs mode fuel pins ds hash parts base gate jobs sharedId ledger 0 unit).
Local Notation step := (T.Step mode fuel pins ds hash parts base gate jobs sharedId).

(** Only a Loop PC needs the returning round. In either case the caller
    gets the same publication continuation and a frame for other lanes. *)
Lemma return_one ledger before i :
 SD.Ready (T.runtime before) -> T.tasks before i=Some (working i) ->
 exists next,
 SD.Ready (T.runtime next) /\ SD.Frame (T.runtime before) (T.runtime next) /\
 T.tasks next i=Some (T.Working (origin i) (Datatypes.S i) (returned (points i))) /\
 (forall j,j<>i->T.tasks next j=T.tasks before j) /\
 (forall program trace after,effects ledger program next trace after tt ->
   effects ledger program before trace after tt).
Proof.
 intros Ready At. unfold working,resume in At.
 destruct (needsRead (points i)).
 - destruct (SD.stopped_read (T.runtime before) (Datatypes.S i) Ready) as (runtime & Read & Good & Frame).
   set (next:=T.updated before i
     (T.Working (origin i) (Datatypes.S i) (returned (points i))) runtime).
   assert (Advance:step ledger before (T.Advanced i (WS.events None SD.search)) next).
   { unfold next,returned. eapply T.advance.
     - exact At.
     - exact (return_round i (timing (points i)) (low (points i)) (high (points i)) _ _ Read). }
   exists next. split;[exact Good|split;[exact Frame|]].
   split;[unfold next;cbn [T.updated T.tasks];apply T.put_same|split].
   + intros j Different. unfold next. cbn [T.updated T.tasks]. apply T.put_other. exact Different.
   + intros program trace after Run. eapply TE.progress;[exact Advance|exact Run].
 - exists before. split;[exact Ready|split;[repeat split;reflexivity|]].
   split;[exact At|split;[intros;reflexivity|intros;assumption]].
Qed.

Lemma wait ledger handles : NoDup handles -> forall before,
 SD.Ready (T.runtime before) ->
 (forall i,In i handles -> T.tasks before i=Some (working i)) ->
 exists after,
 effects ledger (Dn.drain handles) before (map waited handles) after tt /\
 SD.Ready (T.runtime after) /\ SD.Frame (T.runtime before) (T.runtime after) /\
 forall i,In i handles -> T.tasks after i=Some (T.Completed (origin i) (reply i)).
Proof.
 intro Unique. induction Unique as [|h rest Fresh Unique IH];intros before Ready Has.
 - exists before. split;[constructor|split;[exact Ready|]].
   split;[repeat split;reflexivity|intros i Empty;contradiction].
 - destruct (return_one ledger before h Ready (Has h (or_introl eq_refl)))
     as (next & Valid & Frame & Returned & Other & Progress).
   set (cell:=T.Completed (origin h) (reply h)).
   set (published:=T.updated next h cell (T.runtime next)).
   assert (Publish:step ledger next (T.Published h (timing (points h))) published).
   { unfold published,cell,reply. eapply T.publish. exact Returned. }
   assert (Completed:T.tasks published h=Some cell).
   { unfold published. cbn [T.updated T.tasks]. apply T.put_same. }
   assert (Still:forall i,In i rest -> T.tasks published i=Some (working i)).
   { intros i At. assert (Different:i<>h) by (intro Same;subst i;contradiction).
     unfold published. cbn [T.updated T.tasks]. rewrite T.put_other,Other by exact Different.
     exact (Has _ (or_intror At)). }
   destruct (IH published Valid Still) as (after & Tail & Final & Last & Replies).
   exists after. split.
   + apply Progress. eapply TE.progress;[exact Publish|].
     cbn [Dn.drain map waited]. eapply TE.wait_stored;[exact Completed|exact Tail].
   + split;[exact Final|split].
     * destruct Frame as (C1 & L1 & S1 & N1).
       destruct Last as (C2 & L2 & S2 & N2).
       exact (conj (eq_trans C2 C1) (conj (eq_trans L2 L1)
         (conj (eq_trans S2 S1) (eq_trans N2 N1)))).
     * intros i [Same|At];[subst i|exact (Replies i At)].
       eapply TE.completed;[exact Tail|exact Completed].
Qed.

(** The wait reads the closure on this shutdown trajectory, and each
    result extends its own previously captured workerLoop history. *)
Theorem drain stride programs prior old later entry tStart handles committed cleanup
 site actors mid log out :
 handles=lanes ->
 History stride programs prior old later entry tStart handles
   committed cleanup site actors mid log ->
 SS.Valid hash base gate ds jobs mid -> CL.Cleanup mid out ->
 (forall i,In i handles -> exists birth,
   SS.tasks mid (Datatypes.S i)=Some (R.task birth (boundary (points i)))) ->
 exists ticks reference after,
 G.Call TR.Drain unit 0 (SS.drainRef mid) ticks reference (Dn.drain handles) /\
 length ticks<=3 /\
 effects (SS.origins mid) (Dn.drain handles) (T.state out (resumed mid))
   (map waited handles) after tt /\
 SD.Ready (T.runtime after) /\ SD.Frame out (T.runtime after) /\
 forall i,In i handles ->
   SS.tasks mid (Datatypes.S i)=Some (R.task (origin i) (boundary (points i))) /\
   control (P.initial (origin i)) (log (Datatypes.S i)++finish (points i))
     (T.control (returned (points i))) /\
   T.tasks after i=Some (T.Completed (origin i) (reply i)).
Proof.
 intros Size HistoryNow Valid Walk Positions.
 destruct HistoryNow as (early & refined & shutdown & table & ticks & reference &
   _ & _ & _ & _ & _ & Read & Bound & _ & Absent & Present).
 assert (Fit:forall i,In i handles ->
   SS.tasks mid (Datatypes.S i)=Some (R.task (origin i) (boundary (points i))) /\
   control (P.initial (origin i)) (log (Datatypes.S i))
     (P.control (length ds) (boundary (points i)))).
 { intros i At. destruct (Positions i At) as [birth Task].
   destruct (Present i At) as (_ & pc & Actual & Path).
   assert (Equal:pc=boundary (points i)) by congruence.
   subst pc. exact (conj Actual Path). }
 assert (Free:forall i,S.busy (SS.tasks mid) (Datatypes.S i)=false).
 { intro i. unfold S.busy. destruct (in_dec Nat.eq_dec i handles) as [Inside|Outside].
   - rewrite (proj1 (Fit i Inside)). unfold boundary. destruct (needsRead (points i));reflexivity.
   - rewrite (proj2 (Absent i Outside)). reflexivity. }
 assert (Has:forall i,In i handles ->
   T.tasks (T.state out (resumed mid)) i=Some (working i)).
 { intros i At. cbn [T.tasks]. unfold resumed. rewrite (proj1 (Fit i At)). reflexivity. }
 assert (Unique:NoDup handles) by (rewrite Size;apply seq_NoDup).
 destruct (wait (SS.origins mid) handles Unique (T.state out (resumed mid))
   (ready _ _ Valid Walk Free) Has) as (after & Drain & Ready & Frame & Completed).
 exists ticks,reference,after.
 split;[exact Read|split;[exact Bound|split;[exact Drain|]]].
 split;[exact Ready|split;[exact Frame|]].
 intros i At. destruct (Fit i At) as [Task Path].
 split;[exact Task|split;[|exact (Completed i At)]].
 eapply WT.append;[exact Path|apply finish_control].
Qed.
End Wait.
End Program.
End SourceParallelWorkerRegisteredHistory.
Print Assumptions SourceParallelWorkerRegisteredHistory.registered
 SourceParallelWorkerRegisteredHistory.drain.
