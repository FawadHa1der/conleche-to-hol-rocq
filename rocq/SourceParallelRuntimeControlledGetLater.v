(** Packet meaning persists from literal result acquisition into any later
    initialized runtime continuation. The read or publication witness comes
    from the selected source branch, not from an independent certificate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeControlledAcquire SourceParallelRuntimeControlledAcquireReceipt
 SourceParallelRuntimeControlledCommit SourceParallelRuntimeControlledWait SourceParallelRuntimeControlledWaitReceipt
 SourceParallelRuntimeAcquireOrigin SourceParallelRuntimeAppend SourceParallelCallerHistory
 SourcePromiseAcquirePrelude SourcePromiseCallerScheduler SourcePromiseFineHistory SourceParallelInstallBody
 SourceParallelRuntimeControlledGet SourceParallelCallerReceipt SourceParallelRuntimeProjection SourceParallelRuntimeReceiptTransport.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledGetLater.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem observed_later stride programs prefix before visits middle tail final packet:
 0<parts->SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits middle->
 SourceParallelCallerReceipt.Returned SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs visits key packet->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs middle tail final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises SourceParallelRuntimeMixedLive.Value final)key.
Proof.
 intros Parts Prefix Read Receipt Later.
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Read)as(joined & Initialized & Early & Reads).
 destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Initialized _ _ Later)as(full & Full & Before & After).
 eapply SourceParallelRuntimeProjection.received;[exact Parts|exact Full|].
 eapply SourceParallelRuntimeReceiptTransport.weaken;[exact Receipt|intros endpoint Member;apply Before;apply Reads;exact Member].
Qed.
Theorem packet_exact stride programs prefix before after tail final packet:
 0<parts->key<length ds->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeControlledGet.Executed mode fuel pins ds hash parts base gate jobs owner key before after(Some packet)->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs after tail final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises SourceParallelRuntimeMixedLive.Value final)key.
Proof.
 intros Parts Bound Prefix(acquired & choice & Acquire & Branch)Later.
 destruct(SourceParallelRuntimeControlledAcquire.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key before acquired choice Acquire)as[first First].
 destruct choice as[observed| |].
 - destruct Branch as[Same Answer];injection Answer as Equal;subst observed after.
   destruct(SourceParallelRuntimeControlledAcquireReceipt.received SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key before acquired packet Acquire)as[read[Read Receipt]].
   eapply observed_later;[exact Parts|exact Prefix|exact Read|exact Receipt|exact Later].
 - destruct Branch as[installed[Installed Answer]];injection Answer as Equal;subst installed.
   destruct Acquire as[Acquire Attached].
   destruct(SourceParallelRuntimeAcquireOrigin.self SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key stride programs prefix before acquired Prefix Acquire)
   as(originPrefix & origin & OriginPrefix & Take).
   eapply SourceParallelRuntimeControlledCommit.packet_exact;[exact Parts|exact Bound| |exact Take|exact Installed|].
   + exact(SourceParallelRuntimeMachine.callers SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ OriginPrefix).
   + exact(SourceParallelRuntimeMachine.callers SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Later).
 - destruct Branch as[waiting Wait].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
   destruct(SourceParallelRuntimeControlledWaitReceipt.received SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key acquired waiting after packet Wait)as[read[Read Receipt]].
   eapply observed_later;[exact Parts|exact Initialized|exact Read|exact Receipt|exact Later].
Qed.
End Program.
End SourceParallelRuntimeControlledGetLater.
Print Assumptions SourceParallelRuntimeControlledGetLater.packet_exact.
