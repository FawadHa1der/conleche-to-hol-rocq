(** The initialized common runtime derives live-reference readiness from
    its own execution, including fresh calls after a previous return. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceTypedRefGetCall SourceLiveMachine SourceLiveCommands SourceLivePendingCoherence SourceLiveCoherencePreservation
 SourceLiveReferenceInitial SourceLiveReferenceWrites SourceParallelEffectInitial SourceParallelEffectMachine.
Unset Implicit Arguments.
Module SourceParallelRuntimeCoherence.
Section Result.
Context(T:Type).
Lemma live_initial workers programs:
 SourceLivePendingCoherence.Coherent T(SourceLiveMachine.state T(SourceLiveReferenceInitial.initial workers)(fun owner=>SourceLiveMachine.Running T(programs owner))).
Proof.
 intros owner field index cell At Busy.
 assert(Available:SourceTypedRefGetCall.Available nat unit owner cell).
 { destruct(SourceLiveReferenceInitial.available workers owner)as[Current Start];destruct field;[apply Current with(index:=index)|apply Start with(index:=index)];exact At. }
 exfalso;exact(SourceLivePendingCoherence.available_not_busy cell owner Available Busy).
Qed.
Lemma initial ds hash base gate jobs stride programs:
 SourceLivePendingCoherence.Coherent T(SourceParallelCallerMachine.live T(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)).
Proof. apply live_initial. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem one before after:
 SourceParallelRuntimeMachine.Step T mode fuel pins ds hash parts base gate jobs before after->
 SourceLivePendingCoherence.Coherent T(SourceParallelCallerMachine.live T before)->
 SourceLivePendingCoherence.Coherent T(SourceParallelCallerMachine.live T after).
Proof.
 intro Step;destruct Step as[s out Primitive|s owner value program Returned];intro Good.
 - destruct Primitive;try exact Good;eapply SourceLiveCoherencePreservation.one;[exact H|exact Good].
 - eapply SourceLivePendingCoherence.enter;[exact Good|exact Returned].
Qed.
Theorem trace before visits after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->
 SourceLivePendingCoherence.Coherent T(SourceParallelCallerMachine.live T before)->
 SourceLivePendingCoherence.Coherent T(SourceParallelCallerMachine.live T after).
Proof. intro Run;induction Run;intro Good;[exact Good|apply IHRun;eapply one;[exact H|exact Good]]. Qed.
Theorem initialized stride programs visits after:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 SourceLivePendingCoherence.Coherent T(SourceParallelCallerMachine.live T after).
Proof. intro Run;eapply trace;[exact Run|apply initial]. Qed.
End Program.
End Result.
End SourceParallelRuntimeCoherence.
Print Assumptions SourceParallelRuntimeCoherence.initialized.
