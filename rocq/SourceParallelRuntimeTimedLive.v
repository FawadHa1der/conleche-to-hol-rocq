(** The literal installTimed live guard is evaluated once. Enabled
    begin/idle calls execute in the common mixed-result runtime; disabled
    branches execute no reference instruction. Logical actor and display
    lane remain separate, including the disabled commit-helper lane. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeLiveCall SourceParallelRuntimeMixedLive SourceParallelRuntimeFramedLive
 SourceLiveMachine SourceLiveCommands SourceLiveProgramBounds SourceLiveReferenceWrites.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelRuntimeTimedLive.
Definition enabled(s:SourceParallelCallerMachine.State SourceParallelRuntimeMixedLive.Value):=0<?length(SourceLiveReferenceWrites.current(SourceLiveMachine.live SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value s))).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner:nat).
Definition Guarded (active:bool) program before visits after:=if active then
 exists calls,visits=before::calls /\ SourceParallelRuntimeLiveCall.Call SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs owner
 (SourceParallelRuntimeMixedLive.embed unit program(fun _=>SourceParallelRuntimeMixedLive.Done))before calls after SourceParallelRuntimeMixedLive.Done
 else visits=[before] /\ after=before.
Theorem actual active program before visits after:Guarded active program before visits after->
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 unfold Guarded;destruct active;[intros(calls & Visits & Call);subst visits;eapply SourceParallelRuntimeLiveCall.executed;exact Call|intros[Visits After];subst visits after;constructor].
Qed.
Theorem complete active program stride programs prefix before previous:
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)prefix before->
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return previous)->
 SourceLiveProgramBounds.Bounded unit(length(SourceLiveReferenceWrites.current(SourceLiveMachine.live SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before))))(length(SourceLiveReferenceWrites.starts(SourceLiveMachine.live SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before))))program->
 exists visits after,Guarded active program before visits after /\
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after /\
 SourceParallelRuntimeFramedLive.Frame SourceParallelRuntimeMixedLive.Value owner before after /\
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return(if active then SourceParallelRuntimeMixedLive.Done else previous)).
Proof.
 intros Prefix Previous Bound;destruct active.
 - destruct(SourceParallelRuntimeMixedLive.mapped mode fuel pins ds hash parts base gate jobs owner unit program(fun _=>SourceParallelRuntimeMixedLive.Done)stride programs prefix before previous Prefix Previous Bound)
   as(calls & after & value & events & Call & Source & Frame).
   assert(Returned:SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return SourceParallelRuntimeMixedLive.Done)).
   { destruct Call as[old[Before[Run Returned]]];exact Returned. }
   exists(before::calls),after;split;[exists calls;split;[reflexivity|exact Call]|split;[eapply SourceParallelRuntimeLiveCall.executed;exact Call|split;assumption]].
 - exists[before],before;split;[split;reflexivity|split;[constructor|split;[repeat split;intros;reflexivity|exact Previous]]].
Qed.
Theorem begin_complete lane key time stride programs prefix before previous:
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)prefix before->
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return previous)->
 exists visits after,Guarded(enabled before)(SourceLiveCommands.begin lane key time)before visits after /\
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after /\
 SourceParallelRuntimeFramedLive.Frame SourceParallelRuntimeMixedLive.Value owner before after /\
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return(if enabled before then SourceParallelRuntimeMixedLive.Done else previous)).
Proof. intros Prefix Previous;eapply complete;[exact Prefix|exact Previous|apply SourceLiveProgramBounds.begin]. Qed.
Theorem idle_complete active lane stride programs prefix before previous:
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial SourceParallelRuntimeMixedLive.Value ds hash base gate jobs stride programs)prefix before->
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return previous)->
 exists visits after,Guarded active(SourceLiveCommands.idle lane)before visits after /\
 SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after /\
 SourceParallelRuntimeFramedLive.Frame SourceParallelRuntimeMixedLive.Value owner before after /\
 SourceLiveMachine.actors SourceParallelRuntimeMixedLive.Value(SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value after)owner=SourceLiveMachine.Running SourceParallelRuntimeMixedLive.Value(SourceLiveCommands.Return(if active then SourceParallelRuntimeMixedLive.Done else previous)).
Proof. intros Prefix Previous;eapply complete;[exact Prefix|exact Previous|apply SourceLiveProgramBounds.idle]. Qed.
Theorem enabled_same before visits after:SourceParallelRuntimeMachine.Trace SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after->enabled after=enabled before.
Proof. intro Run;unfold enabled;rewrite(proj1(SourceParallelRuntimeMachine.live_sizes SourceParallelRuntimeMixedLive.Value mode fuel pins ds hash parts base gate jobs before visits after Run));reflexivity. Qed.
End Program.
End SourceParallelRuntimeTimedLive.
Print Assumptions SourceParallelRuntimeTimedLive.begin_complete.
