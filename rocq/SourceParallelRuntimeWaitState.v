(** A returning literal waitDone advances the available promise prefix.
    Its own slot comes from the publishing worker behind the actual record
    read, and persists through unlock/reset/accounting. No independent
    own-slot certificate, successful wakeup or final publication is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceParallelRuntimeWaitControl SourceParallelRuntimeWaitReceipt
 SourceParallelRuntimeTraceCut SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeAppend
 SourcePromiseCallerScheduler SourcePromiseCallerAvailable SourcePromiseCallerPromiseHistory
 SourcePromiseRecordCall SourcePromiseFineSchedulerExecution SourceParallelInstallBody
 SourcePromiseLookupAvailable SourceDeferredPromiseReadStable SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourceParallelRuntimeWaitState.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition promises(s:SourceParallelCallerMachine.State T):=SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s))).
Theorem available stride programs prefix before visits after packet:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceParallelRuntimeWaitControl.Runs T mode fuel pins ds hash parts base gate jobs owner key(SourceParallelRuntimeWaitControl.state T before SourceParallelRuntimeWaitControl.Start)visits(SourceParallelRuntimeWaitControl.state T after(SourceParallelRuntimeWaitControl.Done(Some packet)))->
 SourcePromiseLookupAvailable.Before key(promises before)->SourcePromiseLookupAvailable.Before(S key)(promises after).
Proof.
 intros Prefix Run Earlier.
 assert(Receipt:SourceParallelRuntimeWaitReceipt.Origin T mode fuel pins ds hash parts base gate jobs owner key visits packet).
 { eapply SourceParallelRuntimeWaitReceipt.origins;[exact Run|intros s Inside;exact Inside|intros observed Impossible;discriminate|reflexivity]. }
 destruct Receipt as[readBefore[readAfter[Before[After Read]]]].
 destruct(SourceParallelRuntimeWaitControl.actual T mode fuel pins ds hash parts base gate jobs owner key _ _ _ Run)as[raw[Actual Members]].
 destruct(SourceParallelRuntimeAppend.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Actual)
 as(joined & Full & Early & Late).
 destruct(SourceParallelRuntimeTraceCut.cut T mode fuel pins ds hash parts base gate jobs _ _ _ Full(SourceParallelRuntimeWaitControl.machine T readAfter)(Late _ (Members _ After)))
 as[readPrefix[readSuffix[ReadPrefix ReadSuffix]]].
 pose proof(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ ReadPrefix)as InitializedRead.
 pose proof(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ ReadSuffix)as Suffix.
 destruct(SourcePromiseRecordCall.peek_reply mode fuel pins ds hash parts base gate jobs owner key
 (SourceParallelCallerMachine.caller T(SourceParallelRuntimeWaitControl.machine T readBefore))(SourceParallelCallerMachine.caller T(SourceParallelRuntimeWaitControl.machine T readAfter))packet Read)as[cell[At Reply]].
 destruct(SourcePromiseCallerAvailable.replied mode fuel pins ds hash parts base gate jobs _ key cell packet owner InitializedRead At Reply)as[answer Own].
 assert(Last:SourceDeferredPromiseLookup.slot(promises after)key=Some answer).
 { eapply SourceDeferredPromiseReadStable.slot.
   - exact(SourcePromiseCallerPromiseHistory.projected mode fuel pins ds hash parts base gate jobs _ _ Suffix).
   - exact(SourcePromiseCallerPromiseHistory.initialized mode fuel pins ds hash parts base gate jobs _ InitializedRead).
   - exact Own. }
 intros index Bound;destruct(Nat.eq_dec index key)as[Same|Different].
 - subst index;exists answer;exact Last.
 - apply(SourcePromiseCallerPromiseHistory.available mode fuel pins ds hash parts base gate jobs _ _ key
   (SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix)
   (SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Actual)Earlier index);lia.
Qed.
End Program.
End SourceParallelRuntimeWaitState.
Print Assumptions SourceParallelRuntimeWaitState.available.
