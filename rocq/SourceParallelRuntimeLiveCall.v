(** A single dynamically entered live-reference call runs its literal
    program to its actual return. Other actors may enter calls between any
    instructions; the selected actor cannot replace its own program mid-call.
    The resulting source read/write trace is derived from the same shared
    execution, rather than supplied as an independent result assumption. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceLiveMachine SourceLiveCommands SourceLiveCommandHistory.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeLiveCall.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Definition program s:=SourceLiveCommandHistory.erase T(SourceLiveMachine.actors T(SourceParallelCallerMachine.live T s)owner).
Inductive Step:SourceParallelCallerMachine.State T->SourceParallelCallerMachine.State T->Prop:=
 |primitive:forall s out,SourceParallelCallerMachine.Step T mode fuel pins ds hash parts base gate jobs s out->Step s out
 |foreign:forall s other value next,owner<>other->
   SourceLiveMachine.actors T(SourceParallelCallerMachine.live T s)other=SourceLiveMachine.Running T(SourceLiveCommands.Return value)->Step s(SourceParallelRuntimeMachine.entered T s other next).
Inductive Runs:SourceParallelCallerMachine.State T->list(SourceParallelCallerMachine.State T)->SourceParallelCallerMachine.State T->Prop:=
 |done:forall s,Runs s[s]s
 |more:forall s mid visits out,Step s mid->Runs mid visits out->Runs s(s::visits)out.
Theorem one before after:Step before after->exists events,SourceLiveCommandHistory.Runs T(program before)events(program after).
Proof.
 intro Run;destruct Run as[s out Actual|s other value next Different Returned].
 - destruct Actual;try(exists[];constructor).
   exact(SourceLiveCommandHistory.one T _ _ H owner).
 - unfold program,SourceParallelRuntimeMachine.entered;cbn[SourceParallelCallerMachine.live];rewrite SourceLiveCommandHistory.local_other by exact Different;exists[];constructor.
Qed.
Theorem history before visits after:Runs before visits after->exists events,SourceLiveCommandHistory.Runs T(program before)events(program after).
Proof.
 intro Run;induction Run;[exists[];constructor|].
 destruct(one _ _ H)as[prefix First];destruct IHRun as[suffix Rest];exists(prefix++suffix);eapply SourceLiveCommandHistory.append;[exact First|exact Rest].
Qed.
Theorem actual before visits after:Runs before visits after->SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;induction Run;[constructor|eapply SourceParallelRuntimeMachine.more;[|exact IHRun]].
 destruct H as[source target Primitive|source other value next Different Returned];[apply SourceParallelRuntimeMachine.primitive;exact Primitive|eapply SourceParallelRuntimeMachine.live_call;exact Returned].
Qed.
Definition Call code before visits after value:=exists previous,
 SourceLiveMachine.actors T(SourceParallelCallerMachine.live T before)owner=SourceLiveMachine.Running T(SourceLiveCommands.Return previous) /\
 Runs(SourceParallelRuntimeMachine.entered T before owner code)visits after /\ SourceLiveMachine.actors T(SourceParallelCallerMachine.live T after)owner=SourceLiveMachine.Running T(SourceLiveCommands.Return value).
Theorem returned code before visits after value:Call code before visits after value->exists events,SourceLiveCommandHistory.Runs T code events(SourceLiveCommands.Return value).
Proof.
 intros[previous[Previous[Run Returned]]];destruct(history _ _ _ Run)as[events Source].
 unfold program,SourceParallelRuntimeMachine.entered in Source;cbn[SourceParallelCallerMachine.live]in Source;rewrite SourceLiveCommandHistory.local_same,Returned in Source;cbn[SourceLiveCommandHistory.erase]in Source;exists events;exact Source.
Qed.
Theorem executed code before visits after value:Call code before visits after value->SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before(before::visits)after.
Proof.
 intros[previous[Previous[Run Returned]]];eapply SourceParallelRuntimeMachine.more;[eapply SourceParallelRuntimeMachine.live_call;exact Previous|exact(actual _ _ _ Run)].
Qed.
End Program.
End SourceParallelRuntimeLiveCall.
