(** The commit result-acquisition expression executes after locked reads:
    return the actual peek, claim and install here, or run literal waitDone.
    The self-install origin is extracted from the actual acquisition call. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeControlledGet SourceParallelRuntimeControlledAcquire
 SourceParallelRuntimeControlledWait SourceParallelReadAcquireOrigin SourceParallelReadCommit
 SourceParallelReadCalls SourcePromiseAcquirePrelude.
Unset Implicit Arguments.
Module SourceParallelReadGetHistory.
Definition Value:=SourceParallelRuntimeMixedLive.Value.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem actual stride programs prefix before after answer:
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeControlledGet.Executed mode fuel pins ds hash parts base gate jobs owner key before after answer->exists visits,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix(acquired & choice & Acquire & Branch).
 destruct(SourceParallelRuntimeControlledAcquire.actual Value mode fuel pins ds hash parts base gate jobs owner key before acquired choice Acquire)as[first First].
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ First)as FirstRead.
 destruct choice as[packet| |].
 - destruct Branch as[Same Answer];subst after;exists first;exact FirstRead.
 - destruct Branch as[packet[Installed Answer]];destruct Acquire as[Acquire Attached].
   destruct(SourceParallelReadAcquireOrigin.self Value mode fuel pins ds hash parts base gate jobs owner key stride programs prefix before acquired Prefix Acquire)as(originPrefix & origin & OriginPrefix & Take).
   destruct(SourceParallelReadCommit.actual mode fuel pins ds hash parts base gate jobs owner key stride programs originPrefix origin acquired after packet OriginPrefix Take Installed)as[last Last].
   exact(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ FirstRead _ _ Last).
 - destruct Branch as[waiting Wait].
   destruct(SourceParallelRuntimeControlledWait.actual Value mode fuel pins ds hash parts base gate jobs owner key _ _ _ Wait)as[last[Last Members]].
   pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ Last)as LastRead.
   exact(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ FirstRead _ _ LastRead).
Qed.
End Program.
End SourceParallelReadGetHistory.
Print Assumptions SourceParallelReadGetHistory.actual.
