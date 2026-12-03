(** Source-only, uncompiled. These are invariants of SpawnTaskState's one
    actual spawn/worker relation, not a second execution relation. Every
    ledger origin has a corresponding cell in the same reachable pool;
    the same state also contains the registered typed drain reference.
    The whole commit/driver extension and worker-selected foreign steps
    inside blocking subcalls remain open. No completion or native-identity
    conclusion is asserted here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceStats.
From ConLeche Require Import SourceParallelInstallTaskOrigins.
From ConLeche Require Import SourceParallelInstallSpawnPrefix.
From ConLeche Require Import SourceParallelTaskEffects.
From ConLeche Require Import SourceParallelTaskReport.
From ConLeche Require Import SourceParallelTaskRegistration.
From ConLeche Require Import SourceParallelWorkerTaskStore.
From ConLeche Require Import SourceParallelSpawnTaskState.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceTypedRefSingleWriter.
From ConLeche Require Import SourceTypedRefReadOnlyValue.
From ConLeche Require Import SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelSpawnTaskReference.
Module J:=SourceParallelSpawnTaskState.
Module T:=SourceParallelWorkerTaskStore.
Module O:=SourceParallelInstallTaskOrigins.
Module X:=SourceParallelInstallSpawnPrefix.
Module P:=SourceTypedRefProtocol.
Module R:=SourceTypedRefReadOnlyValue.
Definition Covered(s:J.State):=forall origin,In origin(J.origins s)->exists cell,
 T.tasks(J.pool s)(O.handle origin)=Some cell /\ J.cellOrigin cell=origin.
Lemma initial_covered common:Covered(J.initial common).
Proof. intros origin Member;contradiction. Qed.
Lemma replacement_covered(s:J.State)handle oldcell newcell common:
 Covered s->T.tasks(J.pool s)handle=Some oldcell->
 J.cellOrigin newcell=J.cellOrigin oldcell->
 Covered(J.state(T.updated(J.pool s)handle newcell common)
  (J.origins s)(J.drainRef s)(J.pc s)).
Proof.
 intros Before Old Same origin Member.
 destruct(Before origin Member)as[cell[At Origin]].
 cbn[J.pool T.tasks T.updated].
 destruct(Nat.eq_dec(O.handle origin)handle)as[Equal|Different].
 - rewrite Equal in At;rewrite Old in At;injection At as Cells;subst cell.
   exists newcell;split;[rewrite Equal;apply T.put_same|rewrite Same;exact Origin].
 - exists cell;split;[rewrite T.put_other by exact Different;exact At|exact Origin].
Qed.
Lemma allocation_covered(s:J.State)handle sharedId noMark lane actor:
 Covered s->O.Fresh handle(J.origins s)->forall phase,
 Covered(J.state(T.updated(J.pool s)handle
  (T.Working(O.origin handle O.Dedicated(O.worker sharedId noMark lane))actor
   (T.Loop SourceStats.empty None 0 0))(J.runtime s))
  (O.allocate(J.origins s)handle sharedId noMark lane)(J.drainRef s)phase).
Proof.
 intros Before Fresh phase origin Member;cbn[J.origins O.allocate]in Member.
 apply in_app_or in Member;destruct Member as[Old|[Equal|Never]].
 - destruct(Before origin Old)as[cell[At Origin]].
   assert(Different:O.handle origin<>handle).
   { intro Equal;apply Fresh;unfold O.handles;apply in_map_iff;exists origin;split;assumption. }
   exists cell;split;[cbn[J.pool T.tasks T.updated];rewrite T.put_other by exact Different;exact At|exact Origin].
 - subst origin;eexists;split;[cbn[J.pool T.tasks T.updated O.handle];apply T.put_same|reflexivity].
 - contradiction.
Qed.
Definition RefGood(s:J.State):=match J.pc s with
 |X.Start|X.Spawning _ _ _|X.RegisterDrain _ _=>
  J.drainRef s=P.initial(SourceParallelTaskEffects.Return tt)
 |X.AllocateCounters _ tasks|X.CommitReady _ tasks=>
  P.Good(SourceParallelTaskReport.drain tasks)(J.drainRef s) /\
  SourceTypedRefSingleWriter.Safe J.Drain unit None(J.drainRef s) end.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner sharedId:nat)(noMark:bool).
Theorem covered_step before event after:
 J.Step mode fuel pins ds hash parts base gate jobs owner sharedId noMark before event after->
 Covered before->Covered after.
Proof.
 intro Actual;destruct Actual as[workers ledger drain time|
 workers ledger drain time lane tasks handle actor Inside Fresh|
 workers ledger drain time tasks|workers ledger drain time tasks ticks written old Stored|
 workers ledger drain time tasks|s handle origin actor workerPC events next common At Round|
 s handle origin actor timing low high At];intro Good;try exact Good.
 - eapply(allocation_covered(J.state workers ledger drain(X.Spawning time lane tasks))
   handle sharedId noMark lane actor);[exact Good|exact Fresh].
 - eapply replacement_covered;[exact Good|exact At|reflexivity].
 - eapply replacement_covered;[exact Good|exact At|reflexivity].
Qed.
Theorem covered_history before events after:
 J.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark before events after->
 Covered before->Covered after.
Proof. intro Run;induction Run;intro Good;[exact Good|apply IHRun;eapply covered_step;eassumption]. Qed.
Theorem reachable_cell common events s origin:
 J.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark(J.initial common)events s->
 In origin(J.origins s)->exists cell,
 T.tasks(J.pool s)(O.handle origin)=Some cell /\ J.cellOrigin cell=origin.
Proof.
 intros Run Member;apply(covered_history _ _ _ Run(initial_covered common)origin Member).
Qed.
Theorem reference_step before event after:
 J.Step mode fuel pins ds hash parts base gate jobs owner sharedId noMark before event after->
 RefGood before->RefGood after.
Proof.
 intro Actual;destruct Actual as[workers ledger drain time|
 workers ledger drain time lane tasks handle actor Inside Fresh|
 workers ledger drain time tasks|workers ledger drain time tasks ticks written old Stored|
 workers ledger drain time tasks|s handle origin actor workerPC events next common At Round|
 s handle origin actor timing low high At];intro Good;
 unfold RefGood in *;cbn[J.pc J.drainRef]in *;try exact Good.
 rewrite Good in Stored;unfold SourceParallelTaskRegistration.setDrain in Stored.
 destruct(R.swap_initial J.Drain unit(SourceParallelTaskEffects.Return tt)
 (SourceParallelTaskReport.drain tasks)owner ticks written old Stored)as[Value Available].
 split;[exact Value|apply R.available_safe;exact Available].
Qed.
Theorem reference_history before events after:
 J.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark before events after->
 RefGood before->RefGood after.
Proof. intro Run;induction Run;intro Good;[exact Good|apply IHRun;eapply reference_step;eassumption]. Qed.
Theorem reachable_reference common events s started tasks:
 J.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark(J.initial common)events s->
 J.pc s=X.CommitReady started tasks->
 P.Good(SourceParallelTaskReport.drain tasks)(J.drainRef s) /\
 SourceTypedRefSingleWriter.Safe J.Drain unit None(J.drainRef s).
Proof.
 intros Run Ready.
 assert(Initial:RefGood(J.initial common))by reflexivity.
 pose proof(reference_history _ _ _ Run Initial)as Good;unfold RefGood in Good;rewrite Ready in Good;exact Good.
Qed.
(** This directly discharges reference Good/Safe at a state whose task pool
    was actually created by the same history. No arbitrary taskBefore is
    introduced. The later reader-only interval is still explicit: a full
    driver/commit relation has not yet derived that interval. *)
Theorem registered_get common events s started tasks interval before reader ticks after closure:
 J.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark(J.initial common)events s->
 J.pc s=X.CommitReady started tasks->R.Runs J.Drain unit(J.drainRef s)interval before->
 SourceTypedRefGetCall.Call J.Drain unit reader before ticks after closure->
 closure=SourceParallelTaskReport.drain tasks /\
 P.Good(SourceParallelTaskReport.drain tasks)after /\
 SourceTypedRefSingleWriter.Safe J.Drain unit None after.
Proof.
 intros Run Ready Interval Read.
 destruct(reachable_reference _ _ _ _ _ Run Ready)as[Good Safe].
 destruct(R.history J.Drain unit _ _ _ _ Interval Good Safe)as[AtRead[SafeRead Observed]].
 exact(R.get_call J.Drain unit _ reader before ticks after closure AtRead SafeRead Read).
Qed.
End Program.
End SourceParallelSpawnTaskReference.
