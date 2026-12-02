(** Common primitive execution with explicit boundaries for successive
    live-reference calls. A new live program may enter only after that actor's
    previous program returned. Entry changes only residual control: all actual
    references and caller records are retained. The enclosing source task PCs
    must select the program; this layer alone does not certify that selection. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourcePromiseCallerScheduler
 SourceLiveMachine SourceLiveCommands SourceLiveMachineInvariant SourceLiveReferenceWrites.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeMachine.
Section Result.
Context(T:Type).
Definition entered(s:SourceParallelCallerMachine.State T)owner program:=
 SourceParallelCallerMachine.state T(SourceParallelCallerMachine.caller T s)(SourceLiveMachine.local T(SourceParallelCallerMachine.live T s)owner(SourceLiveMachine.Running T program))(SourceParallelCallerMachine.stop T s)(SourceParallelCallerMachine.self T s)(SourceParallelCallerMachine.counters T s).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Step:SourceParallelCallerMachine.State T->SourceParallelCallerMachine.State T->Prop:=
 |primitive:forall s out,SourceParallelCallerMachine.Step T mode fuel pins ds hash parts base gate jobs s out->Step s out
 |live_call:forall s owner value program,
   SourceLiveMachine.actors T(SourceParallelCallerMachine.live T s)owner=SourceLiveMachine.Running T(SourceLiveCommands.Return value)->Step s(entered s owner program).
Inductive Trace:SourceParallelCallerMachine.State T->list(SourceParallelCallerMachine.State T)->SourceParallelCallerMachine.State T->Prop:=
 |done:forall s,Trace s[s]s
 |more:forall s mid visits out,Step s mid->Trace mid visits out->Trace s(s::visits)out.
Theorem caller_one before after:Step before after->SourceParallelCallerMachine.caller T after=SourceParallelCallerMachine.caller T before \/ SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.caller T before)(SourceParallelCallerMachine.caller T after).
Proof. intro Run;destruct Run;[exact(SourceParallelCallerMachine.caller_one T mode fuel pins ds hash parts base gate jobs _ _ H)|left;reflexivity]. Qed.
Theorem callers before visits after:Trace before visits after->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.caller T before)(SourceParallelCallerMachine.caller T after).
Proof.
 intro Run;induction Run;[constructor|].
 destruct(caller_one _ _ H)as[Same|Actual];[rewrite<-Same;exact IHRun|eapply SourcePromiseCallerScheduler.more;[exact Actual|exact IHRun]].
Qed.
Theorem included before visits after:SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->Trace before visits after.
Proof. intro Run;induction Run;[constructor|eapply more;[apply primitive;exact H|exact IHRun]]. Qed.
Theorem live_one before after:Step before after->SourceLiveMachineInvariant.Effect(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))(SourceLiveMachine.live T(SourceParallelCallerMachine.live T after)).
Proof.
 intro Run;destruct Run as[s out Actual|s owner value program Returned];[destruct Actual;try apply SourceLiveMachineInvariant.unchanged;eapply SourceLiveMachineInvariant.actual;exact H|apply SourceLiveMachineInvariant.unchanged].
Qed.
Theorem live_sizes before visits after:Trace before visits after->
 length(SourceLiveReferenceWrites.current(SourceLiveMachine.live T(SourceParallelCallerMachine.live T after)))=length(SourceLiveReferenceWrites.current(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))) /\
 length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live T(SourceParallelCallerMachine.live T after)))=length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))).
Proof.
 intro Run;induction Run;[split;reflexivity|destruct(SourceLiveMachineInvariant.lengths _ _(live_one _ _ H));destruct IHRun;split;congruence].
Qed.
Theorem live_model before visits after:Trace before visits after->forall values,
 SourceLiveReferenceWrites.Model values(SourceLiveMachine.live T(SourceParallelCallerMachine.live T before))->exists next,
 SourceLiveReferenceWrites.Model next(SourceLiveMachine.live T(SourceParallelCallerMachine.live T after)).
Proof.
 intro Run;induction Run;intros values Model;[exists values;exact Model|].
 destruct(SourceLiveMachineInvariant.valid _ _(live_one _ _ H)values Model)as[next Good];exact(IHRun next Good).
Qed.
End Program.
End Result.
End SourceParallelRuntimeMachine.
