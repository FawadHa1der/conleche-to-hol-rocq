(** Uncompiled source draft. ParInstall.lean 993--1000 stores a closure;
    Main.lean 480--487 reads and invokes it after the two flushes. This
    connects the existing spawn prefix, typed get and concrete task cells.
    A finite drain execution is an operational input, not a termination
    claim. Native ref/task identities and the full driver reference frame
    remain refinements; reader-only intervals explicitly exclude overwrite.
    Spawn-prefix ambient steps interleave only between prefix macro steps;
    stored task progress retains its existing noMark=true install guard. *)
From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceTypedRefProtocol.
From ConLeche Require Import SourceTypedRefSingleWriter.
From ConLeche Require Import SourceTypedRefGetCall.
From ConLeche Require Import SourceTypedRefReadOnlyValue.
From ConLeche Require Import SourceParallelInstallSpawnPrefix.
From ConLeche Require Import SourceParallelTaskEffects.
From ConLeche Require Import SourceParallelTaskReport.
From ConLeche Require Import SourceParallelTaskRegistration.
From ConLeche Require Import SourceParallelWorkerTaskStore.
From ConLeche Require Import SourceParallelStoredTaskEffects.
From ConLeche Require Import SourceProcessEffects.
From ConLeche Require Import SourceProcessMain.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelMainStoredDrain.
Definition Drain:=SourceParallelTaskRegistration.Drain.
Definition emptyDrain:SourceTypedRefProtocol.State Drain unit:=SourceTypedRefProtocol.initial(SourceParallelTaskEffects.Return tt).
Definition RefGood(s:SourceParallelInstallSpawnPrefix.State):Prop:=match SourceParallelInstallSpawnPrefix.pc s with
 |SourceParallelInstallSpawnPrefix.Start|SourceParallelInstallSpawnPrefix.Spawning _ _ _|SourceParallelInstallSpawnPrefix.RegisterDrain _ _=>SourceParallelInstallSpawnPrefix.drainRef s=emptyDrain
 |SourceParallelInstallSpawnPrefix.AllocateCounters _ tasks|SourceParallelInstallSpawnPrefix.CommitReady _ tasks=>
 SourceTypedRefProtocol.Good(SourceParallelTaskReport.drain tasks)(SourceParallelInstallSpawnPrefix.drainRef s) /\
 (forall who,SourceTypedRefGetCall.Available Drain unit who(SourceParallelInstallSpawnPrefix.drainRef s)) end.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner sharedId:nat)(noMark:bool).
Theorem prefix_one before event after:
 SourceParallelInstallSpawnPrefix.Step mode fuel pins ds hash parts base gate jobs owner sharedId noMark before event after->
 RefGood before->RefGood after.
Proof.
 intro Actual;destruct Actual as[common ledger drain t|common ledger drain t w tasks h Inside Fresh|
 common ledger drain t tasks|common ledger drain t tasks ticks written old Stored|
 common ledger drain t tasks|before after Ambient];intro Good;
 unfold RefGood in *;cbn[SourceParallelInstallSpawnPrefix.pc SourceParallelInstallSpawnPrefix.drainRef SourceParallelInstallSpawnPrefix.withRuntime]in *;try exact Good.
 rewrite Good in Stored;unfold SourceParallelTaskRegistration.setDrain,emptyDrain in Stored.
 exact(SourceTypedRefReadOnlyValue.swap_initial Drain unit(SourceParallelTaskEffects.Return tt)(SourceParallelTaskReport.drain tasks)
 owner ticks written old Stored).
Qed.
Theorem prefix_history before events after:
 SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark before events after->
 RefGood before->RefGood after.
Proof.
 intro Actual;induction Actual;intro Good;[exact Good|apply IHActual;eapply prefix_one;eassumption].
Qed.
Theorem entry_reference common ledger events entry:
 SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark
 (SourceParallelInstallSpawnPrefix.initial common ledger emptyDrain)events(SourceParallelInstallSpawnPrefix.atEntry entry)->
 SourceTypedRefProtocol.Good(SourceParallelTaskReport.drain(SourceParallelInstallSpawnPrefix.entryTasks entry))(SourceParallelInstallSpawnPrefix.entryDrain entry) /\
 SourceTypedRefSingleWriter.Safe Drain unit None(SourceParallelInstallSpawnPrefix.entryDrain entry).
Proof.
 intro Prefix.
 assert(Initial:RefGood(SourceParallelInstallSpawnPrefix.initial common ledger emptyDrain))by reflexivity.
 destruct(prefix_history _ _ _ Prefix Initial)as[Good Ready].
 split;[exact Good|apply SourceTypedRefReadOnlyValue.available_safe;exact Ready].
Qed.
(** The cell value conclusion of SpawnPrefix.ready alone did not establish
    this result. entry_reference additionally derives protocol Good and
    no pending writers from the actual initial reference and set trace. *)
Theorem registered_get common ledger prefix entry interval before reader ticks after closure:
 SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark
 (SourceParallelInstallSpawnPrefix.initial common ledger emptyDrain)prefix(SourceParallelInstallSpawnPrefix.atEntry entry)->
 SourceTypedRefReadOnlyValue.Runs Drain unit(SourceParallelInstallSpawnPrefix.entryDrain entry)interval before->
 SourceTypedRefGetCall.Call Drain unit reader before ticks after closure->
 closure=SourceParallelTaskReport.drain(SourceParallelInstallSpawnPrefix.entryTasks entry) /\
 SourceTypedRefProtocol.Good(SourceParallelTaskReport.drain(SourceParallelInstallSpawnPrefix.entryTasks entry))after /\
 SourceTypedRefSingleWriter.Safe Drain unit None after.
Proof.
 intros Prefix Interval Read.
 destruct(entry_reference common ledger prefix entry Prefix)as[Good Safe].
 destruct(SourceTypedRefReadOnlyValue.history Drain unit _ _ _ _ Interval Good Safe)as[AtRead[SafeRead Events]].
 exact(SourceTypedRefReadOnlyValue.get_call Drain unit _ reader before ticks after closure AtRead SafeRead Read).
Qed.
(** The invoked program is the actual get reply, not a premise equating
    that reply to drain. Each wait result is derived from the task table;
    a task's Except error remains a returned value, not an IO exception.
    The last conjunct forgets typed/ref/task subevents, preserving Main's
    successful-flush, successful-call order and UInt8 exit conversion. *)
Theorem stored_finish common ledger prefix entry interval before reader ticks reference closure
 taskBefore events taskAfter value code:
 SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark
 (SourceParallelInstallSpawnPrefix.initial common ledger emptyDrain)prefix(SourceParallelInstallSpawnPrefix.atEntry entry)->
 SourceTypedRefReadOnlyValue.Runs Drain unit(SourceParallelInstallSpawnPrefix.entryDrain entry)interval before->
 SourceTypedRefGetCall.Call Drain unit reader before ticks reference closure->
 SourceParallelStoredTaskEffects.Runs mode fuel pins ds hash parts base gate jobs sharedId(SourceParallelInstallSpawnPrefix.entryOrigins entry)reader
 closure taskBefore events taskAfter value->
 closure=SourceParallelTaskReport.drain(SourceParallelInstallSpawnPrefix.entryTasks entry) /\ exists replies,
 map fst replies=SourceParallelInstallSpawnPrefix.entryTasks entry /\
 events=map(fun pair=>SourceParallelTaskEffects.Waited(fst pair)(snd pair))replies /\ value=tt /\
 Forall(fun pair=>exists origin,
 SourceParallelWorkerTaskStore.tasks taskAfter(fst pair)=Some(SourceParallelWorkerTaskStore.Completed origin(snd pair)))replies /\
 SourceProcessEffects.Runs(SourceProcessMain.finish code)
 (SourceProcessMain.flushTrace++[(SourceProcessEffects.ReadDrain,inr tt);
 (SourceProcessEffects.CallDrain,inr value)])(SourceProcessEffects.Halted(code mod 256)).
Proof.
 intros Prefix Interval Read Invoke.
 destruct(registered_get common ledger prefix entry interval before reader ticks reference closure
 Prefix Interval Read)as[Closure Rest].
 split;[exact Closure|rewrite Closure in Invoke].
 destruct(SourceParallelStoredTaskEffects.drain_stored mode fuel pins ds hash parts base gate jobs sharedId(SourceParallelInstallSpawnPrefix.entryOrigins entry)reader
 (SourceParallelInstallSpawnPrefix.entryTasks entry)taskBefore events taskAfter value Invoke)
 as[replies[Handles[Events[Value Stored]]]].
 exists replies;split;[exact Handles|split;[exact Events|split;[exact Value|split;[exact Stored|]]]].
 apply SourceProcessMain.finish_run.
Qed.
End Program.
(** Serial/early-return paths that never register workers retain Main's
    original no-op closure. No parallel-prefix premise is imposed here. *)
Theorem unregistered_get interval before reader ticks after closure:
 SourceTypedRefReadOnlyValue.Runs Drain unit emptyDrain interval before->
 SourceTypedRefGetCall.Call Drain unit reader before ticks after closure->closure=SourceParallelTaskEffects.Return tt.
Proof.
 intros Interval Read.
 assert(Good:SourceTypedRefProtocol.Good(SourceParallelTaskEffects.Return tt)emptyDrain)by apply SourceTypedRefProtocol.initial_good.
 assert(Safe:SourceTypedRefSingleWriter.Safe Drain unit None emptyDrain)
 by apply SourceTypedRefSingleWriter.initialized.
 destruct(SourceTypedRefReadOnlyValue.history Drain unit _ _ _ _ Interval Good Safe)as[AtRead[SafeRead Events]].
 exact(proj1(SourceTypedRefReadOnlyValue.get_call Drain unit _ reader before ticks after closure AtRead SafeRead Read)).
Qed.
End SourceParallelMainStoredDrain.
