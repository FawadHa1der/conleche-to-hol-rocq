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
Module P:=SourceTypedRefProtocol.
Module R:=SourceTypedRefReadOnlyValue.
Module X:=SourceParallelInstallSpawnPrefix.
Module E:=SourceParallelTaskEffects.
Module T:=SourceParallelWorkerTaskStore.
Module S:=SourceParallelStoredTaskEffects.
Definition Drain:=SourceParallelTaskRegistration.Drain.
Definition emptyDrain:P.State Drain unit:=P.initial(E.Return tt).
Definition RefGood(s:X.State):Prop:=match X.pc s with
 |X.Start|X.Spawning _ _ _|X.RegisterDrain _ _=>X.drainRef s=emptyDrain
 |X.AllocateCounters _ tasks|X.CommitReady _ tasks=>
 P.Good(SourceParallelTaskReport.drain tasks)(X.drainRef s) /\
 (forall who,SourceTypedRefGetCall.Available Drain unit who(X.drainRef s)) end.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner sharedId:nat)(noMark:bool).
Theorem prefix_one before event after:
 X.Step mode fuel pins ds hash parts base gate jobs owner sharedId noMark before event after->
 RefGood before->RefGood after.
Proof.
 intro Actual;destruct Actual as[common ledger drain t|common ledger drain t w tasks h Inside Fresh|
 common ledger drain t tasks|common ledger drain t tasks ticks written old Stored|
 common ledger drain t tasks|before after Ambient];intro Good;
 unfold RefGood in *;cbn[X.pc X.drainRef X.withRuntime]in *;try exact Good.
 rewrite Good in Stored;unfold SourceParallelTaskRegistration.setDrain,emptyDrain in Stored.
 exact(R.swap_initial Drain unit(E.Return tt)(SourceParallelTaskReport.drain tasks)
 owner ticks written old Stored).
Qed.
Theorem prefix_history before events after:
 X.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark before events after->
 RefGood before->RefGood after.
Proof.
 intro Actual;induction Actual;intro Good;[exact Good|apply IHActual;eapply prefix_one;eassumption].
Qed.
Theorem entry_reference common ledger events entry:
 X.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark
 (X.initial common ledger emptyDrain)events(X.atEntry entry)->
 P.Good(SourceParallelTaskReport.drain(X.entryTasks entry))(X.entryDrain entry) /\
 SourceTypedRefSingleWriter.Safe Drain unit None(X.entryDrain entry).
Proof.
 intro Prefix.
 assert(Initial:RefGood(X.initial common ledger emptyDrain))by reflexivity.
 destruct(prefix_history _ _ _ Prefix Initial)as[Good Ready].
 split;[exact Good|apply R.available_safe;exact Ready].
Qed.
(** The cell value conclusion of SpawnPrefix.ready alone did not establish
    this result. entry_reference additionally derives protocol Good and
    no pending writers from the actual initial reference and set trace. *)
Theorem registered_get common ledger prefix entry interval before reader ticks after closure:
 X.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark
 (X.initial common ledger emptyDrain)prefix(X.atEntry entry)->
 R.Runs Drain unit(X.entryDrain entry)interval before->
 SourceTypedRefGetCall.Call Drain unit reader before ticks after closure->
 closure=SourceParallelTaskReport.drain(X.entryTasks entry) /\
 P.Good(SourceParallelTaskReport.drain(X.entryTasks entry))after /\
 SourceTypedRefSingleWriter.Safe Drain unit None after.
Proof.
 intros Prefix Interval Read.
 destruct(entry_reference common ledger prefix entry Prefix)as[Good Safe].
 destruct(R.history Drain unit _ _ _ _ Interval Good Safe)as[AtRead[SafeRead Events]].
 exact(R.get_call Drain unit _ reader before ticks after closure AtRead SafeRead Read).
Qed.
(** The invoked program is the actual get reply, not a premise equating
    that reply to drain. Each wait result is derived from the task table;
    a task's Except error remains a returned value, not an IO exception.
    The last conjunct forgets typed/ref/task subevents, preserving Main's
    successful-flush, successful-call order and UInt8 exit conversion. *)
Theorem stored_finish common ledger prefix entry interval before reader ticks reference closure
 taskBefore events taskAfter value code:
 X.Runs mode fuel pins ds hash parts base gate jobs owner sharedId noMark
 (X.initial common ledger emptyDrain)prefix(X.atEntry entry)->
 R.Runs Drain unit(X.entryDrain entry)interval before->
 SourceTypedRefGetCall.Call Drain unit reader before ticks reference closure->
 S.Runs mode fuel pins ds hash parts base gate jobs sharedId(X.entryOrigins entry)reader
 closure taskBefore events taskAfter value->
 closure=SourceParallelTaskReport.drain(X.entryTasks entry) /\ exists replies,
 map fst replies=X.entryTasks entry /\
 events=map(fun pair=>E.Waited(fst pair)(snd pair))replies /\ value=tt /\
 Forall(fun pair=>exists origin,
 T.tasks taskAfter(fst pair)=Some(T.Completed origin(snd pair)))replies /\
 SourceProcessEffects.Runs(SourceProcessMain.finish code)
 (SourceProcessMain.flushTrace++[(SourceProcessEffects.ReadDrain,inr tt);
 (SourceProcessEffects.CallDrain,inr value)])(SourceProcessEffects.Halted(code mod 256)).
Proof.
 intros Prefix Interval Read Invoke.
 destruct(registered_get common ledger prefix entry interval before reader ticks reference closure
 Prefix Interval Read)as[Closure Rest].
 split;[exact Closure|rewrite Closure in Invoke].
 destruct(S.drain_stored mode fuel pins ds hash parts base gate jobs sharedId(X.entryOrigins entry)reader
 (X.entryTasks entry)taskBefore events taskAfter value Invoke)
 as[replies[Handles[Events[Value Stored]]]].
 exists replies;split;[exact Handles|split;[exact Events|split;[exact Value|split;[exact Stored|]]]].
 apply SourceProcessMain.finish_run.
Qed.
End Program.
(** Serial/early-return paths that never register workers retain Main's
    original no-op closure. No parallel-prefix premise is imposed here. *)
Theorem unregistered_get interval before reader ticks after closure:
 R.Runs Drain unit emptyDrain interval before->
 SourceTypedRefGetCall.Call Drain unit reader before ticks after closure->closure=E.Return tt.
Proof.
 intros Interval Read.
 assert(Good:P.Good(E.Return tt)emptyDrain)by apply P.initial_good.
 assert(Safe:SourceTypedRefSingleWriter.Safe Drain unit None emptyDrain)
 by apply SourceTypedRefSingleWriter.initialized.
 destruct(R.history Drain unit _ _ _ _ Interval Good Safe)as[AtRead[SafeRead Events]].
 exact(proj1(R.get_call Drain unit _ reader before ticks after closure AtRead SafeRead Read)).
Qed.
End SourceParallelMainStoredDrain.
