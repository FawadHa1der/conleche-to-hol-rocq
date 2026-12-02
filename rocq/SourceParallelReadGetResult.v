(** Every returned packet of the literal three-branch commit acquisition
    has its checker meaning at any later actual runtime endpoint. The
    successful claim/read derives all index bounds; none is a premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReadMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeControlledGet SourceParallelRuntimeControlledAcquire
 SourceParallelRuntimeControlledAcquireReceipt SourceParallelRuntimeControlledWaitReceipt
 SourceParallelReadAcquireOrigin SourceParallelReadCommitResult SourceParallelReadLaterReceipt
 SourceParallelReadCalls SourceParallelReadPacketHistory SourcePromiseAcquirePrelude SourcePromiseFineHistory.
Unset Implicit Arguments.
Module SourceParallelReadGetResult.
Definition Value:=SourceParallelRuntimeMixedLive.Value.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem exact stride programs prefix before after packet suffix final:
 0<parts->
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeControlledGet.Executed mode fuel pins ds hash parts base gate jobs owner key before after(Some packet)->
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs after suffix final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelReadPacketHistory.promises Value final)key.
Proof.
 intros Parts Prefix(acquired & choice & Acquire & Branch)Later.
 destruct(SourceParallelRuntimeControlledAcquire.actual Value mode fuel pins ds hash parts base gate jobs owner key before acquired choice Acquire)as[first First].
 pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ First)as FirstRead.
 destruct choice as[observed| |].
 - destruct Branch as[Same Answer];injection Answer as Equal;subst observed after.
   destruct(SourceParallelRuntimeControlledAcquireReceipt.received Value mode fuel pins ds hash parts base gate jobs owner key before acquired packet Acquire)as[visits[Call Receipt]].
   pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ Call)as ReadCall.
   eapply SourceParallelReadLaterReceipt.exact;[exact Parts|exact Prefix|exact ReadCall|exact Receipt|exact Later].
 - destruct Branch as[installed[Installed Answer]];injection Answer as Equal;subst installed.
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ FirstRead)as[acquiredPrefix AcquiredPrefix].
   destruct Acquire as[Acquire Attached].
   destruct(SourceParallelReadAcquireOrigin.self Value mode fuel pins ds hash parts base gate jobs owner key stride programs prefix before acquired Prefix Acquire)as(originPrefix & origin & OriginPrefix & Take).
   exact(SourceParallelReadCommitResult.exact mode fuel pins ds hash parts base gate jobs owner key stride programs originPrefix origin acquiredPrefix acquired after packet suffix final Parts OriginPrefix AcquiredPrefix Take Installed Later).
 - destruct Branch as[waiting Wait].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ FirstRead)as[acquiredPrefix AcquiredPrefix].
   destruct(SourceParallelRuntimeControlledWaitReceipt.received Value mode fuel pins ds hash parts base gate jobs owner key acquired waiting after packet Wait)as[visits[Call Receipt]].
   pose proof(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ Call)as ReadCall.
   eapply SourceParallelReadLaterReceipt.exact;[exact Parts|exact AcquiredPrefix|exact ReadCall|exact Receipt|exact Later].
Qed.
End Program.
End SourceParallelReadGetResult.
Print Assumptions SourceParallelReadGetResult.exact.
