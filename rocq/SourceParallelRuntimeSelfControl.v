(** Exact private-statistics reference calls in the common runtime.
    Only the selected reference changes. The source get/swap invocation,
    real ticks and returned reply determine execution; a generic runtime
    trace or expected final stored value is never a call premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeReferences SourceTypedRefGetCall SourceTypedRefSwapControl SourceTypedRefProtocol SourceStats.
Unset Implicit Arguments.
Module SourceParallelRuntimeSelfControl.
Section Result.
Context(T:Type).
Definition Read owner before after value:=
 (exists events,SourceTypedRefGetCall.Call SourceStats.WStats unit owner
  (SourceParallelCallerMachine.self T before)events(SourceParallelCallerMachine.self T after)value) /\
 after=SourceParallelRuntimeReferences.self_changed T before(SourceParallelCallerMachine.self T after).
Definition Write owner before after value:=
 (exists events old,SourceTypedRefSwapControl.Call SourceStats.WStats unit owner value
  (SourceParallelCallerMachine.self T before)events(SourceParallelCallerMachine.self T after)old) /\
 after=SourceParallelRuntimeReferences.self_changed T before(SourceParallelCallerMachine.self T after).
Theorem read_caller owner before after value:Read owner before after value->
 SourceParallelCallerMachine.caller T after=SourceParallelCallerMachine.caller T before.
Proof. intros[Call Frame];rewrite Frame;reflexivity. Qed.
Theorem write_caller owner before after value:Write owner before after value->
 SourceParallelCallerMachine.caller T after=SourceParallelCallerMachine.caller T before.
Proof. intros[Call Frame];rewrite Frame;reflexivity. Qed.
Theorem read_complete owner before old:
 SourceTypedRefProtocol.Good old(SourceParallelCallerMachine.self T before)->
 SourceTypedRefGetCall.Available SourceStats.WStats unit owner(SourceParallelCallerMachine.self T before)->
 exists after value,Read owner before after value /\
 SourceTypedRefGetCall.Available SourceStats.WStats unit owner(SourceParallelCallerMachine.self T after) /\
 exists last,SourceTypedRefProtocol.Good last(SourceParallelCallerMachine.self T after).
Proof.
 intros Good Available.
 destruct(SourceTypedRefGetCall.complete SourceStats.WStats unit owner(SourceParallelCallerMachine.self T before)old Good Available)
 as(events & out & value & Call & Bound & Ready & last & Valid).
 exists(SourceParallelRuntimeReferences.self_changed T before out),value;split.
 - split;[exists events;exact Call|reflexivity].
 - split;[exact Ready|exists last;exact Valid].
Qed.
Theorem write_complete owner before replacement old:
 SourceTypedRefProtocol.Good old(SourceParallelCallerMachine.self T before)->
 SourceTypedRefGetCall.Available SourceStats.WStats unit owner(SourceParallelCallerMachine.self T before)->
 exists after,Write owner before after replacement /\
 SourceTypedRefGetCall.Available SourceStats.WStats unit owner(SourceParallelCallerMachine.self T after) /\
 SourceTypedRefProtocol.Good replacement(SourceParallelCallerMachine.self T after).
Proof.
 intros Good Available.
 destruct(SourceTypedRefSwapControl.complete SourceStats.WStats unit owner replacement(SourceParallelCallerMachine.self T before)old Good Available)
 as(events & out & value & Call & Bound & Ready & Valid).
 exists(SourceParallelRuntimeReferences.self_changed T before out);split.
 - split;[exists events,value;exact Call|reflexivity].
 - split;assumption.
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem read_actual owner before after value:Read owner before after value->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[[events Call]Frame].
 destruct(SourceParallelRuntimeReferences.self_lift T mode fuel pins ds hash parts base gate jobs _ _ _
  (SourceTypedRefGetCall.actual SourceStats.WStats unit owner _ _ _ _ Call)before eq_refl)as[visits Actual].
 exists visits;rewrite Frame;exact Actual.
Qed.
Theorem write_actual owner before after value:Write owner before after value->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[[events[old Call]]Frame].
 destruct(SourceParallelRuntimeReferences.self_lift T mode fuel pins ds hash parts base gate jobs _ _ _
  (SourceTypedRefSwapControl.actual SourceStats.WStats unit owner value _ _ _ _ Call)before eq_refl)as[visits Actual].
 exists visits;rewrite Frame;exact Actual.
Qed.
End Program.
End Result.
End SourceParallelRuntimeSelfControl.
Print Assumptions SourceParallelRuntimeSelfControl.read_actual.
Print Assumptions SourceParallelRuntimeSelfControl.write_actual.
Print Assumptions SourceParallelRuntimeSelfControl.write_complete.
