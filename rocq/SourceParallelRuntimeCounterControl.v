(** The literal counter callback runs in the real modifyGet protocol.
    Its selected release tick determines the updated cell and returned unit;
    generic runtime traces and value certificates are derived afterward. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeReferences SourceParallelCommitCounters SourceTypedRefModifyControl
 SourceTypedRefGetCall SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceParallelRuntimeCounterControl.
Section Result.
Context(T:Type).
Definition Call owner t0 t1 before after actual:=
 (exists events,SourceTypedRefModifyControl.Call(list nat)unit owner(SourceParallelCommitCounters.callback t0 t1)
  (SourceParallelCallerMachine.counters T before)events(SourceParallelCallerMachine.counters T after)actual) /\
 after=SourceParallelRuntimeReferences.counters_changed T before(SourceParallelCallerMachine.counters T after).
Theorem caller owner t0 t1 before after actual:Call owner t0 t1 before after actual->
 SourceParallelCallerMachine.caller T after=SourceParallelCallerMachine.caller T before.
Proof. intros[Run Frame];rewrite Frame;reflexivity. Qed.
Theorem frame owner t0 t1 before after actual:Call owner t0 t1 before after actual->
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\
 SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\
 SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before.
Proof. intros[Run Frame];rewrite Frame;split;[reflexivity|split;reflexivity]. Qed.
Theorem written owner t0 t1 before after actual:Call owner t0 t1 before after actual->
 SourceTypedRefProtocol.cell(SourceParallelCallerMachine.counters T after)=Some(SourceParallelCommitCounters.update t0 t1 actual) /\
 SourceTypedRefProtocol.threads(SourceParallelCallerMachine.counters T after)owner=SourceTypedRefProtocol.Returned(inr tt).
Proof.
 intros[[events Run]Frame];exact(SourceTypedRefModifyControl.returned(list nat)unit owner(SourceParallelCommitCounters.callback t0 t1)_ _ _ _ Run).
Qed.
Theorem complete owner t0 t1 before old:
 SourceTypedRefProtocol.Good old(SourceParallelCallerMachine.counters T before)->
 SourceTypedRefGetCall.Available(list nat)unit owner(SourceParallelCallerMachine.counters T before)->
 exists after actual,Call owner t0 t1 before after actual /\
 SourceTypedRefGetCall.Available(list nat)unit owner(SourceParallelCallerMachine.counters T after) /\
 SourceTypedRefProtocol.Good(SourceParallelCommitCounters.update t0 t1 actual)(SourceParallelCallerMachine.counters T after).
Proof.
 intros Good Available.
 destruct(SourceTypedRefModifyControl.complete(list nat)unit owner(SourceParallelCommitCounters.callback t0 t1)(SourceParallelCallerMachine.counters T before)old Good Available)
 as(events & out & actual & Run & Bound & Ready & Valid).
 exists(SourceParallelRuntimeReferences.counters_changed T before out),actual;split.
 - split;[exists events;exact Run|reflexivity].
 - split;assumption.
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem actual owner t0 t1 before after values:Call owner t0 t1 before after values->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[[events Run]Frame].
 destruct(SourceParallelRuntimeReferences.counters_lift T mode fuel pins ds hash parts base gate jobs _ _ _
  (SourceTypedRefModifyControl.history(list nat)unit owner(SourceParallelCommitCounters.callback t0 t1)_ _ _ _ Run)before eq_refl)as[visits Actual].
 exists visits;rewrite Frame;exact Actual.
Qed.
End Program.
End Result.
End SourceParallelRuntimeCounterControl.
Print Assumptions SourceParallelRuntimeCounterControl.written.
Print Assumptions SourceParallelRuntimeCounterControl.complete.
Print Assumptions SourceParallelRuntimeCounterControl.actual.
