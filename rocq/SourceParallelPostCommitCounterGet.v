(** The final cst.get is the actual typed-reference call in the common
    runtime. Its private-reference frame preserves the stop flag and
    every promise, including after the error-cleanup phase. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeReferences
 SourceParallelRuntimeMachine SourceParallelRuntimeCleanupTrace SourceTypedRefGetCall.
Unset Implicit Arguments.
Module SourceParallelPostCommitCounterGet.
Section Value.
Context(T:Type).
Definition Call owner before after values:=
 (exists events,SourceTypedRefGetCall.Call(list nat)unit owner
  (SourceParallelCallerMachine.counters T before)events(SourceParallelCallerMachine.counters T after)values) /\
 after=SourceParallelRuntimeReferences.counters_changed T before(SourceParallelCallerMachine.counters T after).
Theorem stopped owner before after values:Call owner before after values->
 SourceParallelRuntimeCleanupTrace.stopped T before->SourceParallelRuntimeCleanupTrace.stopped T after.
Proof. intros[Read Frame]Stopped;rewrite Frame;exact Stopped. Qed.
Theorem actual mode fuel pins ds hash parts base gate jobs owner before after values:
 Call owner before after values->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[[events Read]Frame].
 destruct(SourceParallelRuntimeReferences.counters_lift T mode fuel pins ds hash parts base gate jobs _ _ _
  (SourceTypedRefGetCall.actual(list nat)unit owner _ _ _ _ Read)before eq_refl)as[visits Actual].
 exists visits;rewrite Frame;exact Actual.
Qed.
End Value.
End SourceParallelPostCommitCounterGet.
