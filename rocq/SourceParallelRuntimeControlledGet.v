(** The commit's entire result-acquisition expression follows its literal
    first-peek/conditional-claim branch: use the observed result, install it
    here, or execute waitDone. No result or runtime receipt is a premise.
    Wait interference still awaits selection by the enclosing task PCs. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeControlledAcquire SourceParallelRuntimeControlledAcquireReceipt
 SourceParallelRuntimeControlledCommit SourceParallelRuntimeControlledWait SourceParallelRuntimeControlledWaitReceipt
 SourceParallelRuntimeAcquireOrigin SourceParallelRuntimeAppend SourceParallelCallerHistory
 SourcePromiseAcquirePrelude SourcePromiseCallerScheduler SourcePromiseFineHistory SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledGet.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Executed before after answer:=exists acquired choice,
 SourceParallelRuntimeControlledAcquire.Call SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key before acquired choice /\
 match choice with
 |SourcePromiseAcquirePrelude.Available packet=>after=acquired /\ answer=Some packet
 |SourcePromiseAcquirePrelude.SelfInstall=>exists packet,
   SourceParallelRuntimeControlledCommit.Executed mode fuel pins ds hash parts base gate jobs owner key acquired after packet /\ answer=Some packet
 |SourcePromiseAcquirePrelude.WaitDone=>exists visits,
   SourceParallelRuntimeControlledWait.Runs SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key
    (SourceParallelRuntimeControlledWait.state SourceParallelRuntimeMixedLive.Value acquired SourceParallelRuntimeControlledWait.Start)visits
    (SourceParallelRuntimeControlledWait.state SourceParallelRuntimeMixedLive.Value after(SourceParallelRuntimeControlledWait.Done answer))
 end.
Theorem actual stride programs prefix before after answer:
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)prefix before->
 Executed before after answer->exists visits,
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix(acquired & choice & Acquire & Branch).
 destruct(SourceParallelRuntimeControlledAcquire.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key before acquired choice Acquire)as[first First].
 destruct choice as[packet| |].
 - destruct Branch as[Same Answer];subst after;exists first;exact First.
 - destruct Branch as[packet[Installed Answer]].
   destruct Acquire as[Acquire Attached].
   destruct(SourceParallelRuntimeAcquireOrigin.self SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key stride programs prefix before acquired Prefix Acquire)
   as(originPrefix & origin & OriginPrefix & Take).
   destruct(SourceParallelRuntimeControlledCommit.actual mode fuel pins ds hash parts base gate jobs owner key origin acquired after packet
    (SourceParallelRuntimeMachine.callers SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ OriginPrefix)Take Installed)as[last Last].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Last)as(visits & Actual & _).
   exists visits;exact Actual.
 - destruct Branch as[waiting Wait].
   destruct(SourceParallelRuntimeControlledWait.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key _ _ _ Wait)as[last[Last Members]].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Last)as(visits & Actual & _).
   exists visits;exact Actual.
Qed.
Theorem packet_exact stride programs prefix before after packet:
 0<parts->key<length ds->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)prefix before->
 Executed before after(Some packet)->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises SourceParallelRuntimeMixedLive.Value after)key.
Proof.
 intros Parts Bound Prefix(acquired & choice & Acquire & Branch).
 destruct(SourceParallelRuntimeControlledAcquire.actual SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key before acquired choice Acquire)as[first First].
 destruct choice as[observed| |].
 - destruct Branch as[Same Answer];injection Answer as Equal;subst observed after.
   exact(SourceParallelRuntimeControlledAcquireReceipt.exact SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key stride programs prefix before acquired packet Parts Prefix Acquire).
 - destruct Branch as[installed[Installed Answer]];injection Answer as Equal;subst installed.
   destruct Acquire as[Acquire Attached].
   destruct(SourceParallelRuntimeAcquireOrigin.self SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key stride programs prefix before acquired Prefix Acquire)
   as(originPrefix & origin & OriginPrefix & Take).
   eapply SourceParallelRuntimeControlledCommit.packet_exact;[exact Parts|exact Bound| |exact Take|exact Installed|constructor].
   exact(SourceParallelRuntimeMachine.callers SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ OriginPrefix).
 - destruct Branch as[waiting Wait].
   destruct(SourceParallelRuntimeAppend.append SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as(joined & Initialized & _).
   exact(SourceParallelRuntimeControlledWaitReceipt.exact SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner key stride programs joined acquired waiting after packet Parts Initialized Wait).
Qed.
End Program.
End SourceParallelRuntimeControlledGet.
Print Assumptions SourceParallelRuntimeControlledGet.actual.
Print Assumptions SourceParallelRuntimeControlledGet.packet_exact.
