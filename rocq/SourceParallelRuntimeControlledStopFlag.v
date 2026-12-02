(** stopWorkers first executes the literal set true on the shared stop
    reference. The actual final atomic exchange determines the stored value;
    the runtime trace and all unrelated-reference frames are derived. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeReferences SourceTypedRefSwapFinishControl SourceTypedRefGetCall SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledStopFlag.
Section Result.
Context(T:Type).
Definition Call owner before after:=
 (exists events old,SourceTypedRefSwapFinishControl.Call bool unit owner true
  (SourceParallelCallerMachine.stop T before)events(SourceParallelCallerMachine.stop T after)old) /\
 after=SourceParallelRuntimeReferences.stop_changed T before(SourceParallelCallerMachine.stop T after).
Theorem caller owner before after:Call owner before after->
 SourceParallelCallerMachine.caller T after=SourceParallelCallerMachine.caller T before.
Proof. intros[Run Frame];rewrite Frame;reflexivity. Qed.
Theorem frame owner before after:Call owner before after->
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\
 SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\
 SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof. intros[Run Frame];rewrite Frame;split;[reflexivity|split;reflexivity]. Qed.
Theorem written owner before after:Call owner before after->
 SourceTypedRefProtocol.cell(SourceParallelCallerMachine.stop T after)=Some true /\
 exists old,SourceTypedRefProtocol.threads(SourceParallelCallerMachine.stop T after)owner=SourceTypedRefProtocol.Returned(inl old).
Proof.
 intros[[events[old Run]]Frame].
 destruct(SourceTypedRefSwapFinishControl.returned bool unit owner true _ _ _ _ Run)as[Cell Reply].
 split;[exact Cell|exists old;exact Reply].
Qed.
Theorem complete owner before old:
 SourceTypedRefProtocol.Good old(SourceParallelCallerMachine.stop T before)->
 SourceTypedRefGetCall.Available bool unit owner(SourceParallelCallerMachine.stop T before)->
 exists after,Call owner before after /\
 SourceTypedRefGetCall.Available bool unit owner(SourceParallelCallerMachine.stop T after) /\
 SourceTypedRefProtocol.Good true(SourceParallelCallerMachine.stop T after).
Proof.
 intros Good Available.
 destruct(SourceTypedRefSwapFinishControl.complete bool unit owner true(SourceParallelCallerMachine.stop T before)old Good Available)
 as(events & out & actual & Run & Bound & Ready & Valid).
 exists(SourceParallelRuntimeReferences.stop_changed T before out);split.
 - split;[exists events,actual;exact Run|reflexivity].
 - split;assumption.
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem actual owner before after:Call owner before after->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[[events[old Run]]Frame].
 destruct(SourceParallelRuntimeReferences.stop_lift T mode fuel pins ds hash parts base gate jobs _ _ _
  (SourceTypedRefSwapFinishControl.actual bool unit owner true _ _ _ _ Run)before eq_refl)as[visits Actual].
 exists visits;rewrite Frame;exact Actual.
Qed.
End Program.
End Result.
End SourceParallelRuntimeControlledStopFlag.
Print Assumptions SourceParallelRuntimeControlledStopFlag.written.
Print Assumptions SourceParallelRuntimeControlledStopFlag.complete.
Print Assumptions SourceParallelRuntimeControlledStopFlag.actual.
