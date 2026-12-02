(** Recover the actual pre-claim state from the source acquisition
    control. A selected self-install branch contains the literal failed
    peek followed by successful tryTake; its initialized origin is derived
    by lifting that very read prefix into the shared runtime. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeReadMachine
 SourceParallelReadTrace SourcePromiseAcquirePrelude SourcePromiseRecordCall.
Unset Implicit Arguments.
Module SourceParallelReadAcquireOrigin.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem self stride programs prefix before acquired:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourcePromiseAcquirePrelude.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseAcquirePrelude.state(SourceParallelCallerMachine.caller T before)(SourcePromiseAcquirePrelude.Reading(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek)))
 (SourcePromiseAcquirePrelude.state(SourceParallelCallerMachine.caller T acquired)(SourcePromiseAcquirePrelude.Done SourcePromiseAcquirePrelude.SelfInstall))->
 exists originPrefix origin,
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)originPrefix origin /\
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T acquired)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true))).
Proof.
 intros Prefix Control.
 pose proof(SourcePromiseAcquirePrelude.selected mode fuel pins ds hash parts base gate jobs owner key _ _ _ Control)as History.
 change(exists observed,
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T before)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek))
 (SourcePromiseRecordCall.state observed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Peeked None))) /\
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state observed(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T acquired)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true))))in History.
 destruct History as[observed[Read Take]].
 pose proof(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Read)as ReadActual.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ ReadActual before eq_refl)as[visits Run].
 pose proof(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run)as Actual.
 pose proof(SourceParallelRuntimeReadMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Actual)as ReadActualTrace.
 destruct(SourceParallelReadTrace.append T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ ReadActualTrace)as[joined[Full Rest]].
 exists joined,(SourceParallelCallerMachine.scheduled T before observed);split;[exact Full|exact Take].
Qed.
End Program.
End SourceParallelReadAcquireOrigin.
Print Assumptions SourceParallelReadAcquireOrigin.self.
