(** Source-only, uncompiled. The phase's ordered task list, origin ledger
    and existing task cells are derived from the same SpawnTaskState
    history. A worker advance/publication changes neither list nor ledger.
    No separate accepted SpawnPrefix run or table-synchronization premise
    is used. Dedicated handles and owner actors remain abstract identities;
    this is not native allocation freshness, completion or termination. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceParallelInstallTaskOrigins.
From ConLeche Require Import SourceParallelInstallSpawnPrefix.
From ConLeche Require Import SourceParallelWorkerTaskStore.
From ConLeche Require Import SourceParallelSpawnTaskState.
From ConLeche Require Import SourceParallelSpawnTaskReference.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelSpawnTaskOrder.
Module J:=SourceParallelSpawnTaskState.
Module R:=SourceParallelSpawnTaskReference.
Module O:=SourceParallelInstallTaskOrigins.
Module T:=SourceParallelWorkerTaskStore.
Module X:=SourceParallelInstallSpawnPrefix.
Definition PhaseSize jobs phase:=match phase with
 |X.Start=>True
 |X.Spawning _ lane tasks=>length tasks=lane /\ lane<=jobs
 |X.RegisterDrain _ tasks|X.AllocateCounters _ tasks|X.CommitReady _ tasks=>length tasks=jobs end.
Definition Layout jobs sharedId noMark(s:J.State):=
 J.origins s=O.ordered sharedId noMark 0(X.taskList(J.pc s)) /\
 NoDup(O.handles(J.origins s)) /\ PhaseSize jobs(J.pc s).
Lemma initial_layout jobs sharedId noMark common:Layout jobs sharedId noMark(J.initial common).
Proof. split;[reflexivity|split;[constructor|exact I]]. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner sharedId:nat)(noMark:bool).
Theorem layout_step before event after:
 J.Step mode fuel pins ds hash parts base gate jobs owner sharedId noMark before event after->
 Layout jobs sharedId noMark before->Layout jobs sharedId noMark after.
Proof.
 intro Actual;destruct Actual as[workers ledger drain time|
 workers ledger drain time lane tasks handle actor Inside Fresh|
 workers ledger drain time tasks|workers ledger drain time tasks ticks written old Stored|
 workers ledger drain time tasks|s handle origin actor workerPC events next common At Round|
 s handle origin actor timing low high At];
 intros[Ledger[Unique Size]];unfold Layout;cbn[J.origins J.pc X.taskList]in *.
 - split;[exact Ledger|split;[exact Unique|cbn[PhaseSize];split;[reflexivity|lia]]].
 - cbn[PhaseSize]in Size;destruct Size as[Length Bound].
   split.
   + unfold O.allocate;rewrite Ledger,O.ordered_snoc;cbn[Nat.add];rewrite Length;reflexivity.
   + split;[apply O.allocation_fresh;assumption|].
     cbn[PhaseSize];rewrite length_app;cbn[length];split;lia.
 - split;[exact Ledger|split;[exact Unique|exact(proj1 Size)]].
 - split;[exact Ledger|split;[exact Unique|exact Size]].
 - split;[exact Ledger|split;[exact Unique|exact Size]].
 - split;[exact Ledger|split;assumption].
 - split;[exact Ledger|split;assumption].
Qed.
Theorem layout_history before events after:
 J.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark before events after->
 Layout jobs sharedId noMark before->Layout jobs sharedId noMark after.
Proof. intro Run;induction Run;intro Good;[exact Good|apply IHRun;eapply layout_step;eassumption]. Qed.
Theorem ready common events s started tasks:
 J.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark(J.initial common)events s->
 J.pc s=X.CommitReady started tasks->
 J.origins s=O.ordered sharedId noMark 0 tasks /\ NoDup tasks /\ length tasks=jobs.
Proof.
 intros Run Ready.
 pose proof(layout_history _ _ _ Run(initial_layout jobs sharedId noMark common))as Good.
 unfold Layout in Good;rewrite Ready in Good;cbn[X.taskList PhaseSize]in Good.
 destruct Good as[Ledger[Unique Size]];split;[exact Ledger|split;[|exact Size]].
 rewrite Ledger,O.ordered_handles in Unique;exact Unique.
Qed.
Theorem ready_lane common events s started tasks index handle:
 J.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark(J.initial common)events s->
 J.pc s=X.CommitReady started tasks->nth_error tasks index=Some handle->
 nth_error(J.origins s)index=Some(O.origin handle O.Dedicated(O.worker sharedId noMark index)).
Proof.
 intros Run Ready At;rewrite(proj1(ready _ _ _ _ _ Run Ready)).
 apply O.ordered_lane;exact At.
Qed.
(** The ith handle in the closure has an actual cell of the ith recorded
    lane in this same reachable pool. It may still be Working; this theorem
    supplies origin and presence, not a fabricated task result. *)
Theorem ready_cell common events s started tasks index handle:
 J.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark(J.initial common)events s->
 J.pc s=X.CommitReady started tasks->nth_error tasks index=Some handle->exists cell,
 T.tasks(J.pool s)handle=Some cell /\
 J.cellOrigin cell=O.origin handle O.Dedicated(O.worker sharedId noMark index).
Proof.
 intros Run Ready At.
 pose proof(ready_lane _ _ _ _ _ _ _ Run Ready At)as OriginAt.
 apply nth_error_In in OriginAt.
 exact(R.reachable_cell mode fuel pins ds hash parts base gate jobs owner sharedId noMark
 common events s(O.origin handle O.Dedicated(O.worker sharedId noMark index))Run OriginAt).
Qed.
End Program.
End SourceParallelSpawnTaskOrder.
