(** A bounded witness for ParInstall.stopWorkers after the main thread
    has reached its call site. The idle mutex must have no owner at this
    point. The stop reference can be temporarily held by a worker.
    This constructs one schedule, with no progress assumption on other
    schedules or on the prefix leading to the call. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceSchedulerMutex
  SourceParallelRefinedNotificationTransport SourceParallelWorkerStopSuffix
  SourceParallelWorkerStopSuffixInvariant SourceParallelWorkerStopOpen
  SourceParallelWorkerStopNoMiss SourceParallelWorkerStopCleanup
  SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopRun.
Import SourceParallelRefinedNotificationTransport.
Module SS := SourceParallelWorkerStopSuffix.
Module M := SourceSchedulerMutex.
Module P := SourceTypedRefProtocol.
Module H := SourceTypedRefHistory.
Module Get := SourceTypedRefGetCall.

(** Only the actual incoming thread and cell tests are needed for the
    invoke and exchange. No later phase requires a worker transition. *)
Lemma main_run s old :
  SS.pc s = SS.SetBegin ->
  Get.Available bool unit 0 (SS.ref s) ->
  P.cell (SS.ref s) = Some old ->
  M.owner (SS.mutex s) = None ->
  (M.threads (SS.mutex s) 0 = M.Idle \/ M.threads (SS.mutex s) 0 = M.Released) ->
  exists out, SS.Runs s [0;0;0;0;0;0] out /\ SS.pc out = SS.Next /\ P.cell (SS.ref out) = Some true.
Proof.
  intros Begin Available Cell Owner Free.
  set (pending := P.update (SS.ref s) 0 (P.WaitingSwap true)).
  set (written := P.mkState (Some true)
    (P.replace (P.threads pending) 0 (P.Returned (inl old)))).
  set (request := M.local (SS.mutex s) 0 M.Acquiring).
  set (claimed := M.claim request 0).
  set (released := M.leave claimed 0 M.Released).
  set (a := SS.stopped s pending SS.SetPending).
  set (b := SS.stopped a written SS.LockBegin).
  set (c := SS.mutexed b request SS.LockPending).
  set (d := SS.mutexed c claimed SS.Unlock).
  set (e := SS.mutexed d released SS.NotifyAll).
  exists (SS.notified e). split; [|split; reflexivity].
  eapply SS.more with (mid:=a).
  { apply SS.invoke_set with (raw:=pending); [exact Begin|].
    unfold H.invoke. destruct Available as [Idle|[answer Done]].
    - rewrite Idle. reflexivity.
    - rewrite Done. reflexivity. }
  eapply SS.more with (mid:=b).
  { apply SS.exchanged_set with (raw:=written) (old:=old); [reflexivity|].
    change (P.tick 0 pending = Some (written,P.Swapped 0 old true)).
    unfold P.tick. change (match P.cell (SS.ref s) with
      | None => Some (pending,@P.Silent bool unit)
      | Some v => Some (P.mkState (Some true) (P.replace (P.threads pending) 0
          (P.Returned (inl v))),P.Swapped 0 v true)
      end = Some (written,P.Swapped 0 old true)).
    rewrite Cell. reflexivity. }
  eapply SS.more with (mid:=c).
  { apply SS.request with (raw:=request); [reflexivity|].
    change (M.begin 0 (SS.mutex s) = Some request).
    unfold M.begin. destruct Free as [Idle|Done]; [rewrite Idle|rewrite Done]; reflexivity. }
  eapply SS.more with (mid:=d).
  { apply SS.acquire with (raw:=claimed); [reflexivity|].
    change (M.acquire 0 request = Some claimed).
    unfold M.acquire. change (M.owner request = None) in Owner.
    rewrite Owner. reflexivity. }
  eapply SS.more with (mid:=e).
  { apply SS.unlock with (raw:=released); reflexivity. }
  eapply SS.more; [apply SS.notify_all; reflexivity|constructor].
Qed.

Theorem stop_enabled hash base gate ds jobs s :
  SS.Valid hash base gate ds jobs s -> SS.pc s = SS.SetBegin ->
  M.owner (SS.mutex s) = None ->
  exists actors out, length actors <= 8 /\ SS.Runs s actors out /\ SS.pc out = SS.Next /\ P.cell (SS.ref out) = Some true.
Proof.
  intros Valid Begin Owner.
  destruct (SourceParallelWorkerStopOpen.open_cell hash base gate ds jobs s Valid Begin)
    as (ticks & ready & old & Bound & Prefix & At & Cell & Mutex).
  pose proof (SourceParallelWorkerStopSuffixInvariant.preserved hash base gate ds jobs
    _ _ _ Prefix Valid) as [Queue [_ [Available _]]].
  unfold SS.MainStop in Available. rewrite At in Available.
  destruct Queue as [_ [_ [_ [_ Free]]]]. rewrite At in Free.
  destruct (main_run ready old At Available Cell (eq_trans (f_equal M.owner Mutex) Owner) Free)
    as (out & Tail & Done).
  exists (ticks ++ [0;0;0;0;0;0]),out. split.
  - rewrite app_length. exact (Nat.add_le_mono _ _ _ _ Bound (Nat.le_refl 6)).
  - split; [exact (SourceParallelWorkerStopCleanup.append _ _ _ Prefix _ _ Tail)|exact Done].
Qed.

Import SourceParallelWorkerStopCleanup.
Theorem initialized_stop_cleanup
 (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat) (noMark:bool)
 stride programs prior old later entry cleanup caller :
 W.Runs ds hash base gate jobs sharedId noMark
   (W.initial ds hash base gate jobs stride programs) prior old ->
 R.Runs (R.embed old) later entry -> M.owner (R.mutex entry) = None ->
 exists actors after out,
   length actors <= 8 /\
   SS.Runs (SS.at_set_begin entry cleanup caller) actors after /\
   SS.pc after = SS.Next /\
   SS.resolveAll after = cleanup /\ SS.site after = caller /\
   SourceParallelWorkerStopCleanup.Cleanup after out /\
   SourceParallelWorkerStopCleanup.Effects after out /\
   (cleanup = false -> out = SS.common after) /\
   (cleanup = true -> SourceParallelWorkerStopCleanup.Serial (length ds) out).
Proof.
  intros Prefix Later Owner.
  pose proof (SourceParallelWorkerStopSuffixInvariant.initialized_entry_fit mode fuel pins ds hash
    parts base gate jobs sharedId noMark stride programs prior old later entry cleanup caller
    Prefix Later) as Valid.
  assert (EntryFree : M.owner (SS.mutex (SS.at_set_begin entry cleanup caller)) = None).
  { unfold SS.mutex. rewrite SS.initial_view. exact Owner. }
  destruct (stop_enabled hash base gate ds jobs _ Valid eq_refl EntryFree)
    as (actors & mid & Bound & Run & Next & Full).
  pose proof (SourceParallelWorkerStopNoMiss.no_missed_stop _ _ _ _ _ _ _ _ Run Valid eq_refl Next)
    as Safe.
  destruct (suffix_frame _ _ _ Run) as [Flag [Site Slots]].
  change (SS.resolveAll mid = cleanup) in Flag.
  change (SS.site mid = caller) in Site.
  change (slots (SS.common mid) = slots (R.common entry)) in Slots.
  rewrite (refined_slots _ _ _ Later), R.embedded_common,
    (claim_slots _ _ _ _ _ _ _ _ _ _ Prefix) in Slots.
  change (slots (SS.common mid) = repeat (Q.initial D.Slot) (length ds)) in Slots.
  assert (Good : AH.Good D.Slot (slots (SS.common mid))).
  { rewrite Slots. apply AH.initial. }
  exists actors,mid. destruct cleanup.
  - destruct (serial _ _ Slots) as [out [Calls All]].
    assert (Executed : Cleanup mid out).
    { split; [exact Next|]. rewrite Flag. split; [exact Full|exact Calls]. }
    exists out. split; [exact Bound|]. split; [exact Run|]. split; [exact Next|].
    split; [exact Flag|]. split; [exact Site|]. split; [exact Executed|].
    split; [exact (effects _ _ Executed Safe Good)|]. split; [discriminate|intro; exact All].
  - assert (Executed : Cleanup mid (SS.common mid)).
    { split; [exact Next|]. rewrite Flag. reflexivity. }
    exists (SS.common mid). split; [exact Bound|]. split; [exact Run|]. split; [exact Next|].
    split; [exact Flag|]. split; [exact Site|]. split; [exact Executed|].
    split; [exact (effects _ _ Executed Safe Good)|]. split; [reflexivity|discriminate].
Qed.

End SourceParallelWorkerStopRun.
Print Assumptions SourceParallelWorkerStopRun.stop_enabled.
Print Assumptions SourceParallelWorkerStopRun.initialized_stop_cleanup.
