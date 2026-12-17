(** Constructive shutdown scheduling at the stopWorkers call site.
    A legacy deferred pop holding the mutex is the only excluded case.
    The sixteen-rule suffix has no legacy pop unlock transition. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerRefinedFoundation SourceParallelRefinedQueueCountInvariant
 SourceParallelWorkerStopSuffix SourceParallelWorkerStopSuffixInvariant
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopMutex
 SourceParallelWorkerStopTicks SourceParallelWorkerStopCountRelease
 SourceParallelWorkerStopRun SourceSchedulerMutex SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopContention.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopMutex.

Definition NoPopOwner (s:R.State) :=
 forall actor birth timing low high, M.owner (R.mutex s)=Some actor ->
   R.tasks s actor<>Some (R.task birth (R.Legacy (W.PopRunning timing low high))).

Lemma release hash base gate ds jobs s :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin -> NoPopOwner (SS.view s) ->
 Within s 18.
Proof.
 intros Valid Begin Allowed.
 pose proof (SourceParallelWorkerStopSuffixInvariant.old_queue_projection
    hash base gate ds jobs s Valid ltac:(rewrite Begin;reflexivity)) as Queue.
 destruct (M.owner (SS.mutex s)) as [actor|] eqn:Owner.
 - pose proof (proj1 (G.mutex_valid hash base gate ds jobs (SS.view s) Queue actor) Owner) as Held.
   assert (Impossible : G.Free (SS.view s) actor -> False).
   { intros [Idle|Released]; congruence. }
   pose proof (proj2 Queue actor) as Fit.
   unfold G.TaskFit in Fit.
   destruct (R.tasks (SS.view s) actor) as [[birth pc]|] eqn:Task;
     [|exact (False_rect _ (Impossible (proj2 Fit)))].
   destruct pc as [old|timing low high idle].
   + exfalso. destruct old; try exact (Impossible (proj2 Fit)).
     eapply Allowed; [exact Owner|exact Task].
   + exact (SourceParallelWorkerStopCountRelease.idle_owner
       hash base gate ds jobs s actor birth timing low high idle Valid Begin Owner Task).
 - exists [],s. split; [repeat constructor|split; [constructor|split;assumption]].
Qed.

Theorem stop_enabled hash base gate ds jobs s :
 SS.Valid hash base gate ds jobs s -> SS.pc s=SS.SetBegin -> NoPopOwner (SS.view s) ->
 exists actors out, length actors<=26 /\ SS.Runs s actors out /\ SS.pc out=SS.Next /\
   P.cell (SS.ref out)=Some true.
Proof.
 intros Valid Begin Allowed.
 destruct (release hash base gate ds jobs s Valid Begin Allowed)
   as (ticks & ready & Bound & Run & At & Owner).
 pose proof (SourceParallelWorkerStopSuffixInvariant.preserved hash base gate ds jobs
   _ _ _ Run Valid) as Next.
 destruct (SourceParallelWorkerStopRun.stop_enabled hash base gate ds jobs ready Next At Owner)
   as (actors & out & TailBound & Tail & Done).
 exists (ticks++actors),out. split; [rewrite app_length;lia|].
 split; [exact (SourceParallelWorkerStopCleanup.append _ _ _ Run _ _ Tail)|exact Done].
Qed.

Theorem initialized
 (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat) (noMark:bool)
 stride programs prior old later entry cleanup caller :
 W.Runs ds hash base gate jobs sharedId noMark
   (W.initial ds hash base gate jobs stride programs) prior old ->
 R.Runs (R.embed old) later entry -> NoPopOwner entry ->
 exists actors synced out, length actors<=28 /\
   SS.Runs (SS.at_set_begin entry cleanup caller) actors synced /\
   SS.resolveAll synced=cleanup /\ SS.site synced=caller /\
   SourceParallelWorkerStopCleanup.Cleanup synced out /\
   SourceParallelWorkerStopCleanup.Effects synced out /\
   (cleanup=false -> out=SS.common synced) /\
   (cleanup=true -> SourceParallelWorkerStopCleanup.Serial (length ds) out).
Proof.
 intros Prefix Later Allowed.
 pose proof (SourceParallelWorkerStopSuffixInvariant.initialized_entry_fit mode fuel pins ds hash
    parts base gate jobs sharedId noMark stride programs prior old later entry cleanup caller
    Prefix Later) as Valid.
 destruct (stop_enabled hash base gate ds jobs _ Valid eq_refl
    ltac:(rewrite SS.initial_view;exact Allowed)) as (actors & after & Bound & Run & Next & _).
 destruct (SourceParallelWorkerStopCleanup.initialized_cleanup mode fuel pins ds hash parts
    base gate jobs sharedId noMark stride programs prior old later entry cleanup caller
    actors after Prefix Later Run Next)
   as (ticks & synced & out & Limit & Steps & Flag & Site & Calls & Effects & Skip & Clean).
 exists (actors++ticks),synced,out. split; [rewrite app_length;lia|].
 split; [exact (SourceParallelWorkerStopCleanup.append _ _ _ Run _ _ Steps)|].
 split; [exact Flag|split; [exact Site|split; [exact Calls|split; [exact Effects|]]]].
 split; [|exact Clean]. intro Off.
 destruct (Skip Off) as [_ [Equal Result]]. rewrite Equal. exact Result.
Qed.
End SourceParallelWorkerStopContention.
