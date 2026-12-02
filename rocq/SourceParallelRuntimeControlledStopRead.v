(** A worker's actual stop.get call in the common runtime. The branch
    value is the reader's retained reply; unrelated runtime components
    remain unchanged even while other reference holders are advanced. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeReferences SourceTypedRefGetCall SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledStopRead.
Section Result.
Context(T:Type).
Definition Call owner before after value:=
 (exists events,SourceTypedRefGetCall.Call bool unit owner(SourceParallelCallerMachine.stop T before)
  events(SourceParallelCallerMachine.stop T after)value) /\
 after=SourceParallelRuntimeReferences.stop_changed T before(SourceParallelCallerMachine.stop T after).
Theorem caller owner before after value:Call owner before after value->
 SourceParallelCallerMachine.caller T after=SourceParallelCallerMachine.caller T before.
Proof. intros[Read Frame];rewrite Frame;reflexivity. Qed.
Theorem returned owner before after value:Call owner before after value->
 SourceTypedRefProtocol.threads(SourceParallelCallerMachine.stop T after)owner=SourceTypedRefProtocol.Returned(inl value).
Proof. intros[[events[mid[Invoke[Ticks Reply]]]]Frame];exact Reply. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem actual owner before after value:Call owner before after value->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[[events Read]Frame].
 destruct(SourceParallelRuntimeReferences.stop_lift T mode fuel pins ds hash parts base gate jobs _ _ _
  (SourceTypedRefGetCall.actual bool unit owner _ _ _ _ Read)before eq_refl)as[visits Actual].
 exists visits;rewrite Frame;exact Actual.
Qed.
Theorem complete stride programs prefix owner before:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourceTypedRefGetCall.Available bool unit owner(SourceParallelCallerMachine.stop T before)->
 exists after value,Call owner before after value /\
 SourceTypedRefGetCall.Available bool unit owner(SourceParallelCallerMachine.stop T after).
Proof.
 intros Prefix Available.
 destruct(SourceParallelRuntimeReferences.stop_initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)as[stored Good].
 destruct(SourceTypedRefGetCall.complete bool unit owner(SourceParallelCallerMachine.stop T before)stored Good Available)
  as[events[out[value[Read[Bound[Ready Last]]]]]].
 exists(SourceParallelRuntimeReferences.stop_changed T before out),value;split.
 - split;[exists events;exact Read|reflexivity].
 - exact Ready.
Qed.
End Program.
End Result.
End SourceParallelRuntimeControlledStopRead.
Print Assumptions SourceParallelRuntimeControlledStopRead.actual.
Print Assumptions SourceParallelRuntimeControlledStopRead.complete.
