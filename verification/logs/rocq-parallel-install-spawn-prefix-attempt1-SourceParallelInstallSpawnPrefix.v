(** ParInstall.lean 992--1001: start clock, ordered dedicated task creation,
    registration of the exact drain closure, then the four-zero counter ref.
    Origins are immutable even when workers progress between source commands.
    SharedStep is a concrete shared-runtime projection, not a worker-PC or
    native task theorem. It deliberately has no task completion/result rule.
    Before AllocateCounters the runtime's counter component is an unused
    projection placeholder; allocation installs the fresh typed reference.
    Native allocation identities and the selection of background steps by
    the spawned worker PCs remain separate refinement obligations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceStats.
From ConLeche Require Import SourceParallelInstallTaskOrigins.
From ConLeche Require Import SourceParallelCallerMachine.
From ConLeche Require Import SourceParallelRuntimeMixedLive.
From ConLeche Require Import SourceParallelRuntimeMachine.
From ConLeche Require Import SourceParallelRuntimeReadMachine.
From ConLeche Require Import SourceParallelRuntimeReferences.
From ConLeche Require Import SourcePromiseCallerScheduler.
From ConLeche Require Import SourceLiveMachine.
From ConLeche Require Import SourceLiveCommands.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceTypedRefHistory.
From ConLeche Require Import SourceTypedRefSwapCall.
From ConLeche Require Import SourceParallelTaskReport.
From ConLeche Require Import SourceParallelTaskRegistration.
From ConLeche Require Import SourceParallelPostCommitProgram.
From ConLeche Require Import SourceParallelPostCommitProgramRefinement.
From ConLeche Require Import SourceParallelPostCommitControl.
From ConLeche Require Import SourceParallelPostCommitIO.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelInstallSpawnPrefix.
Local Notation V:=SourceParallelRuntimeMixedLive.Value.
Local Notation Runtime:=(SourceParallelCallerMachine.State V).
Local Notation Ledger:=SourceParallelInstallTaskOrigins.Ledger.
Local Notation Drain:=SourceParallelTaskRegistration.Drain.
Local Notation DrainState:=(SourceTypedRefProtocol.State Drain unit).
Definition zeros:SourceTypedRefProtocol.State(list nat)unit:=
 @SourceTypedRefProtocol.initial(list nat)unit(repeat 0 4).
Definition countersNew(runtime:Runtime):=
 SourceParallelRuntimeReferences.counters_changed V runtime zeros.
Inductive Phase:=Start|Spawning(tStart nextLane:nat)(tasks:list nat)
 |RegisterDrain(tStart:nat)(tasks:list nat)
 |AllocateCounters(tStart:nat)(tasks:list nat)
 |CommitReady(tStart:nat)(tasks:list nat).
Record State:=state{runtime:Runtime;origins:Ledger;drainRef:DrainState;pc:Phase}.
Definition initial common ledger drain:=state common ledger drain Start.
Definition withRuntime s common:=state common(origins s)(drainRef s)(pc s).
Definition taskList phase:=match phase with
 |Start=>[]|Spawning _ _ tasks|RegisterDrain _ tasks|AllocateCounters _ tasks|CommitReady _ tasks=>tasks end.
Definition DrainTicks:=list(nat*SourceTypedRefProtocol.Event Drain unit).
Inductive Event:=Nanos(value:nat)
 |TaskCreated(handle:nat)(body:SourceParallelInstallTaskOrigins.Body)
 |SpawnLoopEnded|DrainStored(tasks:list nat)(ticks:DrainTicks)
 |CountersAllocated|Shared(before after:Runtime).
Record Entry:=entry{entryStart:nat;entryTasks:list nat;entryRuntime:Runtime;
 entryOrigins:Ledger;entryDrain:DrainState}.
Definition atEntry e:=state(entryRuntime e)(entryOrigins e)(entryDrain e)
 (CommitReady(entryStart e)(entryTasks e)).
Definition postcommit times gate jobs stride e program:=
 SourceParallelPostCommitProgram.whole times gate jobs stride(entryStart e)(entryTasks e)program.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner sharedId:nat)(noMark:bool).
(** These are concrete existing primitive transitions on the objects visible
    to a worker. There is no counter operation: cst belongs to the commit
    thread, and it has not reached its commit call during this prefix. *)
Inductive SharedStep:Runtime->Runtime->Prop:=
 |caller_step:forall before next,
 SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs
  (SourceParallelCallerMachine.caller V before)next->
 SharedStep before(SourceParallelCallerMachine.scheduled V before next)
 |live_step:forall before next,
 SourceLiveMachine.Step V(SourceParallelCallerMachine.live V before)next->
 SharedStep before(SourceParallelCallerMachine.state V(SourceParallelCallerMachine.caller V before)
  next(SourceParallelCallerMachine.stop V before)(SourceParallelCallerMachine.self V before)(SourceParallelCallerMachine.counters V before))
 |stop_step:forall before next event,
 SourceTypedRefHistory.Step bool unit(SourceParallelCallerMachine.stop V before)event next->
 SharedStep before(SourceParallelCallerMachine.state V(SourceParallelCallerMachine.caller V before)
  (SourceParallelCallerMachine.live V before)next(SourceParallelCallerMachine.self V before)(SourceParallelCallerMachine.counters V before))
 |self_step:forall before next event,
 SourceTypedRefHistory.Step SourceStats.WStats unit(SourceParallelCallerMachine.self V before)event next->
 SharedStep before(SourceParallelCallerMachine.state V(SourceParallelCallerMachine.caller V before)
  (SourceParallelCallerMachine.live V before)(SourceParallelCallerMachine.stop V before)next(SourceParallelCallerMachine.counters V before))
 |live_entry:forall before actor value program,
 SourceLiveMachine.actors V(SourceParallelCallerMachine.live V before)actor=
  SourceLiveMachine.Running V(SourceLiveCommands.Return value)->
 SharedStep before(SourceParallelRuntimeMachine.entered V before actor program)
 |locked_count_read:forall actor before after value,
 SourceParallelRuntimeReadMachine.Held V actor before->
 SourceParallelRuntimeReadMachine.Read V ds hash base gate jobs actor before after value->
 SharedStep before after.
Theorem shared_counters before after:SharedStep before after->
 SourceParallelCallerMachine.counters V after=SourceParallelCallerMachine.counters V before.
Proof.
 intro Actual;destruct Actual;try reflexivity.
 exact(proj2(proj2(proj2(SourceParallelRuntimeReadMachine.read_frame V ds hash base gate jobs _ _ _ _ H0)))).
Qed.
Theorem shared_actual before after:SharedStep before after->
 SourceParallelRuntimeReadMachine.Step V mode fuel pins ds hash parts base gate jobs before after.
Proof.
 intro Actual;destruct Actual.
 - apply SourceParallelRuntimeReadMachine.primitive,SourceParallelRuntimeMachine.primitive,
   SourceParallelCallerMachine.scheduler;assumption.
 - apply SourceParallelRuntimeReadMachine.primitive,SourceParallelRuntimeMachine.primitive,
   SourceParallelCallerMachine.progress;assumption.
 - apply SourceParallelRuntimeReadMachine.primitive,SourceParallelRuntimeMachine.primitive;
   eapply SourceParallelCallerMachine.stopping;eassumption.
 - apply SourceParallelRuntimeReadMachine.primitive,SourceParallelRuntimeMachine.primitive;
   eapply SourceParallelCallerMachine.self_stats;eassumption.
 - apply SourceParallelRuntimeReadMachine.primitive;eapply SourceParallelRuntimeMachine.live_call;eassumption.
 - eapply SourceParallelRuntimeReadMachine.locked_read;eassumption.
Qed.
Inductive Step:State->Event->State->Prop:=
 |clock:forall common ledger drain t,
 Step(state common ledger drain Start)(Nanos t)(state common ledger drain(Spawning t 0[]))
 |spawn:forall common ledger drain t w tasks h,
 w<jobs->SourceParallelInstallTaskOrigins.Fresh h ledger->
 Step(state common ledger drain(Spawning t w tasks))
  (TaskCreated h(SourceParallelInstallTaskOrigins.worker sharedId noMark w))
  (state common(SourceParallelInstallTaskOrigins.allocate ledger h sharedId noMark w)drain(Spawning t(S w)(tasks++[h])))
 |spawn_done:forall common ledger drain t tasks,
 Step(state common ledger drain(Spawning t jobs tasks))SpawnLoopEnded
  (state common ledger drain(RegisterDrain t tasks))
 |register:forall common ledger drain t tasks ticks written old,
 SourceParallelTaskRegistration.setDrain owner tasks drain ticks written old->
 Step(state common ledger drain(RegisterDrain t tasks))(DrainStored tasks ticks)
  (state common ledger written(AllocateCounters t tasks))
 |allocate:forall common ledger drain t tasks,
 Step(state common ledger drain(AllocateCounters t tasks))CountersAllocated
  (state(countersNew common)ledger drain(CommitReady t tasks))
 |interleaved:forall before after,SharedStep(runtime before)after->
 Step before(Shared(runtime before)after)(withRuntime before after).
Inductive Runs:State->list Event->State->Prop:=
 |done:forall s,Runs s[]s
 |more:forall before event mid events after,Step before event mid->Runs mid events after->
 Runs before(event::events)after.
Definition PhaseGood s:=match pc s with
 |Start=>True
 |Spawning _ w tasks=>length tasks=w /\ w<=jobs
 |RegisterDrain _ tasks=>length tasks=jobs
 |AllocateCounters _ tasks=>length tasks=jobs /\
  SourceTypedRefProtocol.cell(drainRef s)=Some(SourceParallelTaskReport.drain tasks)
 |CommitReady _ tasks=>length tasks=jobs /\
  SourceTypedRefProtocol.cell(drainRef s)=Some(SourceParallelTaskReport.drain tasks) /\
  SourceParallelCallerMachine.counters V(runtime s)=zeros end.
Definition Good initialLedger s:=
 origins s=initialLedger++SourceParallelInstallTaskOrigins.ordered sharedId noMark 0(taskList(pc s)) /\
 NoDup(SourceParallelInstallTaskOrigins.handles(origins s)) /\ PhaseGood s.
Lemma initial_good common ledger drain:
 NoDup(SourceParallelInstallTaskOrigins.handles ledger)->Good ledger(initial common ledger drain).
Proof. intro Unique;split;[cbn[initial origins pc taskList SourceParallelInstallTaskOrigins.ordered];rewrite app_nil_r;reflexivity|split;[exact Unique|exact I]]. Qed.
Theorem one initialLedger before event after:
 Step before event after->Good initialLedger before->Good initialLedger after.
Proof.
 intro Actual;destruct Actual as[common ledger drain t|common ledger drain t w tasks h Inside Fresh|
 common ledger drain t tasks|common ledger drain t tasks ticks written old Stored|
 common ledger drain t tasks|before after Ambient];
 intros[Ledger[Unique Phase]];unfold Good;cbn[origins runtime pc drainRef taskList withRuntime]in *.
 - split;[exact Ledger|split;[exact Unique|cbn[PhaseGood pc];split;[reflexivity|lia]]].
 - cbn[PhaseGood pc]in Phase;destruct Phase as[Length Bound].
   split.
   + unfold SourceParallelInstallTaskOrigins.allocate;rewrite Ledger,
     SourceParallelInstallTaskOrigins.ordered_snoc;cbn[Nat.add];rewrite Length,app_assoc;reflexivity.
   + split;[apply SourceParallelInstallTaskOrigins.allocation_fresh;assumption|].
     cbn[PhaseGood pc];rewrite length_app;cbn[length];split;lia.
 - split;[exact Ledger|split;[exact Unique|exact(proj1 Phase)]].
 - split;[exact Ledger|split;[exact Unique|]].
   cbn[PhaseGood pc drainRef];split;[exact Phase|].
   destruct Stored as[mid[Invoke[Ticks[Cell Reply]]]];exact Cell.
 - split;[exact Ledger|split;[exact Unique|]].
   cbn[PhaseGood pc runtime drainRef];destruct Phase as[Length Cell];split;[exact Length|split;[exact Cell|reflexivity]].
 - split;[exact Ledger|split;[exact Unique|]].
   unfold PhaseGood in *;cbn[pc drainRef runtime withRuntime];destruct(pc before);try exact Phase.
   destruct Phase as[Length[Cell Counters]];split;[exact Length|split;[exact Cell|]].
   rewrite(shared_counters _ _ Ambient);exact Counters.
Qed.
Theorem history initialLedger before events after:
 Runs before events after->Good initialLedger before->Good initialLedger after.
Proof. intro Actual;induction Actual;intro GoodBefore;[exact GoodBefore|apply IHActual;eapply one;eassumption]. Qed.
Theorem ready common initialLedger initialDrain events e:
 NoDup(SourceParallelInstallTaskOrigins.handles initialLedger)->
 Runs(initial common initialLedger initialDrain)events(atEntry e)->
 entryOrigins e=initialLedger++SourceParallelInstallTaskOrigins.ordered sharedId noMark 0(entryTasks e) /\
 NoDup(SourceParallelInstallTaskOrigins.handles(entryOrigins e)) /\
 length(entryTasks e)=jobs /\
 SourceTypedRefProtocol.cell(entryDrain e)=Some(SourceParallelTaskReport.drain(entryTasks e)) /\
 SourceParallelCallerMachine.counters V(entryRuntime e)=zeros.
Proof.
 intros Unique Actual;exact(history initialLedger _ _ _ Actual(initial_good common initialLedger initialDrain Unique)).
Qed.
Theorem ready_lane common initialLedger initialDrain events e index h:
 NoDup(SourceParallelInstallTaskOrigins.handles initialLedger)->
 Runs(initial common initialLedger initialDrain)events(atEntry e)->
 nth_error(entryTasks e)index=Some h->
 nth_error(entryOrigins e)(length initialLedger+index)=
 Some(SourceParallelInstallTaskOrigins.origin h SourceParallelInstallTaskOrigins.Dedicated
  (SourceParallelInstallTaskOrigins.worker sharedId noMark index)).
Proof.
 intros Unique Actual At;rewrite(proj1(ready common initialLedger initialDrain events e Unique Actual)).
 rewrite nth_error_app2 by lia;replace(length initialLedger+index-length initialLedger)with index by lia.
 apply SourceParallelInstallTaskOrigins.ordered_lane;exact At.
Qed.
Theorem ready_handles common initialLedger initialDrain events e:
 NoDup(SourceParallelInstallTaskOrigins.handles initialLedger)->
 Runs(initial common initialLedger initialDrain)events(atEntry e)->
 NoDup(entryTasks e) /\ forall h,In h(entryTasks e)->
 ~In h(SourceParallelInstallTaskOrigins.handles initialLedger).
Proof.
 intros Unique Actual;destruct(ready common initialLedger initialDrain events e Unique Actual)
 as[Ledger[AllUnique Rest]].
 rewrite Ledger in AllUnique;unfold SourceParallelInstallTaskOrigins.handles in AllUnique.
 rewrite map_app in AllUnique.
 change(NoDup(SourceParallelInstallTaskOrigins.handles initialLedger++
  SourceParallelInstallTaskOrigins.handles(SourceParallelInstallTaskOrigins.ordered sharedId noMark 0(entryTasks e))))in AllUnique.
 rewrite SourceParallelInstallTaskOrigins.ordered_handles in AllUnique.
 destruct(SourceParallelInstallTaskOrigins.appended_unique nat _ _ AllUnique)as[New Disjoint].
 split;[exact New|intros h Later Earlier;exact(Disjoint h Earlier Later)].
Qed.
(** Projection keeps the source command order while forgetting only the
    shared primitive interleavings. Each registration retains all ref ticks. *)
Fixpoint own(events:list Event):list Event:=match events with
 |[]=>[]|Shared _ _::rest=>own rest|event::rest=>event::own rest end.
Lemma own_append first last:own(first++last)=own first++own last.
Proof. induction first as[|event rest IH];[reflexivity|destruct event;cbn[own app];rewrite IH;reflexivity]. Qed.
Definition created tasks:=map(fun item=>TaskCreated(SourceParallelInstallTaskOrigins.handle item)
 (SourceParallelInstallTaskOrigins.code item))(SourceParallelInstallTaskOrigins.ordered sharedId noMark 0 tasks).
Definition head t tasks:=Nanos t::created tasks.
Lemma created_snoc tasks h:created(tasks++[h])=created tasks++
 [TaskCreated h(SourceParallelInstallTaskOrigins.worker sharedId noMark(length tasks))].
Proof.
 unfold created;rewrite SourceParallelInstallTaskOrigins.ordered_snoc,map_app.
 cbn[map SourceParallelInstallTaskOrigins.handle SourceParallelInstallTaskOrigins.code Nat.add];reflexivity.
Qed.
Definition Shape phase events:=match phase with
 |Start=>own events=[]
 |Spawning t _ tasks=>own events=head t tasks
 |RegisterDrain t tasks=>own events=head t tasks++[SpawnLoopEnded]
 |AllocateCounters t tasks=>exists ticks,
  own events=head t tasks++[SpawnLoopEnded;DrainStored tasks ticks]
 |CommitReady t tasks=>exists ticks,
  own events=head t tasks++[SpawnLoopEnded;DrainStored tasks ticks;CountersAllocated]end.
Lemma shape_one initialLedger before event after past:
 Step before event after->Good initialLedger before->Shape(pc before)past->
 Shape(pc after)(past++[event]).
Proof.
 intro Actual;destruct Actual as[common ledger drain t|common ledger drain t w tasks h Inside Fresh|
 common ledger drain t tasks|common ledger drain t tasks ticks written old Stored|
 common ledger drain t tasks|before after Ambient];intros GoodBefore ShapeBefore;
 cbn[pc withRuntime]in *;unfold Shape in *;rewrite own_append;cbn[own].
 - rewrite ShapeBefore;reflexivity.
 - destruct GoodBefore as[Ledger[Unique Phase]];cbn[PhaseGood pc]in Phase;destruct Phase as[Length Bound].
   rewrite ShapeBefore;unfold head;rewrite created_snoc,Length;reflexivity.
 - rewrite ShapeBefore;reflexivity.
 - exists ticks;rewrite ShapeBefore,<-app_assoc;reflexivity.
 - destruct ShapeBefore as[ticks Written];exists ticks;rewrite Written,<-app_assoc;reflexivity.
 - rewrite app_nil_r;exact ShapeBefore.
Qed.
Theorem shape_history initialLedger before events after:
 Runs before events after->forall past,Good initialLedger before->Shape(pc before)past->
 Shape(pc after)(past++events).
Proof.
 intro Actual;induction Actual as[s|before event mid events after First Rest IH];intros past GoodBefore Earlier.
 - rewrite app_nil_r;exact Earlier.
 - replace(past++event::events)with((past++[event])++events)by(rewrite <-app_assoc;reflexivity).
   apply IH.
   + eapply one;[exact First|exact GoodBefore].
   + eapply shape_one;[exact First|exact GoodBefore|exact Earlier].
Qed.
Theorem ready_order common initialLedger initialDrain events e:
 NoDup(SourceParallelInstallTaskOrigins.handles initialLedger)->
 Runs(initial common initialLedger initialDrain)events(atEntry e)->
 exists ticks,own events=Nanos(entryStart e)::created(entryTasks e)++
 [SpawnLoopEnded;DrainStored(entryTasks e)ticks;CountersAllocated].
Proof.
 intros Unique Actual.
 exact(shape_history initialLedger _ _ _ Actual[](initial_good common initialLedger initialDrain Unique)eq_refl).
Qed.
(** A real postcommit execution starts at the produced entry. Its task vector
    and start time are not independently supplied to the macro consumer. *)
Theorem postcommit_from_entry common initialLedger initialDrain events e times stride total
 program reportBefore later after reportAfter calls out:
 NoDup(SourceParallelInstallTaskOrigins.handles initialLedger)->
 Runs(initial common initialLedger initialDrain)events(atEntry e)->
 SourceParallelPostCommitProgram.Run mode fuel pins ds hash parts base gate jobs owner stride total
 (SourceParallelPostCommitIO.t0 times)(postcommit times gate jobs stride e program)
 (entryRuntime e)reportBefore later after reportAfter calls out->
 SourceParallelPostCommitControl.Run mode fuel pins ds hash parts base gate jobs owner stride total times
 (entryStart e)(entryTasks e)program(entryRuntime e)reportBefore
 (SourceParallelPostCommitProgram.io later)after reportAfter calls out /\
 length(entryTasks e)=jobs /\
 SourceTypedRefProtocol.cell(entryDrain e)=Some(SourceParallelTaskReport.drain(entryTasks e)) /\
 SourceParallelCallerMachine.counters V(entryRuntime e)=zeros.
Proof.
 intros Unique Prefix Later;split.
 - exact(SourceParallelPostCommitProgramRefinement.actual mode fuel pins ds hash parts base gate jobs owner stride total
   times(entryStart e)(entryTasks e)program(entryRuntime e)reportBefore later after reportAfter calls out Later).
 - exact(proj2(proj2(ready common initialLedger initialDrain events e Unique Prefix))).
Qed.
End Program.
End SourceParallelInstallSpawnPrefix.
Print Assumptions SourceParallelInstallSpawnPrefix.ready.
Print Assumptions SourceParallelInstallSpawnPrefix.ready_lane.
Print Assumptions SourceParallelInstallSpawnPrefix.ready_order.
