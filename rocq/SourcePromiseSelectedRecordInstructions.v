(** Source-only primitive component of the future joint worker/main machine.
    Every operation is selected by a stored record PC. A publication obtains
    its packet from the same shared worker's Ready phase, not an input packet
    callback. The scheduler update is computed by ConcreteRecordStep.
    Entry from outer worker/Main PCs and the full program remain open. *)
From Stdlib Require Import Lists.List.
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax.
From ConLeche Require Import SourceDeferredBase.
From ConLeche Require Import SourcePromiseConcreteRecordStep.
From ConLeche Require Import SourcePromiseFineRecordAction.
From ConLeche Require Import SourcePromiseFinePhase.
From ConLeche Require Import SourcePromiseFineSchedulerExecution.
From ConLeche Require Import SourcePromiseRecordInvocation.
From ConLeche Require Import SourcePromiseCallerScheduler.
From ConLeche Require Import SourcePromiseCallerForeign.
From ConLeche Require Import SourcePromiseCallerPhaseFrame.
From ConLeche Require Import SourceParallelInstallBody.
From ConLeche Require Import SourceInstallCallerControl.
From ConLeche Require Import SourceInstallPublicationControl.
From ConLeche Require Import SourceInstallRecordState.
From ConLeche Require Import SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseSelectedRecordInstructions.
Inductive Operation:=ReadRecord|ClaimRecord|PublishReady.
Definition Reply:Type:=(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet+bool)%type.
Inductive PC:=Dormant|Invoke(operation:Operation)(key:nat)
 |Waiting(operation:Operation)(key:nat)|Replied(operation:Operation)(key:nat)(reply:Reply).
Record State:=state{machine:SourcePromiseCallerScheduler.State;controls:nat->PC}.
Definition put(controls:nat->PC)(actor:nat)(phase:PC):=fun observer=>if observer=?actor then phase else controls observer.
Definition advanced s actor phase common:=state common(put(controls s)actor phase).
Definition choose s actor operation key:=match operation with
 |ReadRecord=>Some(SourcePromiseFineRecordAction.Read actor)
 |ClaimRecord=>Some(SourcePromiseFineRecordAction.Claim actor)
 |PublishReady=>match SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(machine s))actor with
  |SourcePromiseFinePhase.Ready stored packet=>if stored=?key then Some(SourcePromiseFineRecordAction.Publish actor packet)else None
  |_=>None end
 end.
Lemma chosen s actor operation key action:choose s actor operation key=Some action->
 SourcePromiseRecordInvocation.callers action=[actor] /\
 SourcePromiseFineRecordAction.Allowed(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(machine s)))key action.
Proof.
 destruct operation;cbn[choose].
 - intro Equal;injection Equal as <-;split;[reflexivity|exact I].
 - intro Equal;injection Equal as <-;split;[reflexivity|exact I].
 - destruct(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(machine s))actor)as
    [|stored remaining|stored result|stored result|stored result remaining|stored packet]eqn:Phase;try discriminate.
   destruct(stored=?key)eqn:Key;[|discriminate].
   intro Equal;injection Equal as <-;apply Nat.eqb_eq in Key;subst stored.
   split;[reflexivity|exact Phase].
Qed.
Lemma put_same controls actor phase:put controls actor phase actor=phase.
Proof. unfold put;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma put_other controls actor phase observer:observer<>actor->
 put controls actor phase observer=controls observer.
Proof. intro Different;unfold put;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.BaseIdx)(gate jobs:nat).
Inductive Step:State->nat->State->Prop:=
 |invoke:forall s actor operation key action scheduler,
   controls s actor=Invoke operation key->choose s actor operation key=Some action->
   SourcePromiseCallerScheduler.pending(machine s)actor=None->
   SourcePromiseConcreteRecordStep.run ds hash base gate jobs key action(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(machine s))))=Some scheduler->
   Step s actor(advanced s actor(Waiting operation key)
    (SourcePromiseCallerScheduler.recorded(machine s)action scheduler(SourceInstallCallerControl.replace(SourcePromiseCallerScheduler.pending(machine s))actor(Some key))))
 |tick:forall s actor operation key scheduler,
   controls s actor=Waiting operation key->SourcePromiseCallerScheduler.pending(machine s)actor=Some key->
   SourcePromiseConcreteRecordStep.run ds hash base gate jobs key(SourcePromiseFineRecordAction.Tick actor)(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(machine s))))=Some scheduler->
   Step s actor(advanced s actor(Waiting operation key)
    (SourcePromiseCallerScheduler.recorded(machine s)(SourcePromiseFineRecordAction.Tick actor)scheduler(SourcePromiseCallerScheduler.pending(machine s))))
 |returned:forall s actor operation key cell reply,
   controls s actor=Waiting operation key->SourcePromiseCallerScheduler.pending(machine s)actor=Some key->
   nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(machine s)))key=Some cell->
   SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)actor=SourceTypedRefProtocol.Returned reply->
   Step s actor(advanced s actor(Replied operation key reply)(SourcePromiseCallerScheduler.resumed(machine s)actor)).
Theorem actual before actor after:Step before actor after->
 SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs(machine before)(machine after).
Proof.
 intro Run;destruct Run as[s actor operation key action scheduler At Select Free Physical|
  s actor operation key scheduler At Pending Physical|
  s actor operation key cell reply At Pending Cell Answer];cbn[machine advanced].
 - destruct(chosen s actor operation key action Select)as[Calls Ready].
   eapply SourcePromiseConcreteRecordStep.caller_invoke;[exact Calls|exact Free|exact Ready|exact Physical].
 - eapply SourcePromiseConcreteRecordStep.caller_tick;exact Physical.
 - eapply SourcePromiseCallerScheduler.returned;[exact Pending|exact Cell|exact Answer].
Qed.
Theorem foreign before actor after observer:Step before actor after->observer<>actor->
 SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs observer
  (machine before)(machine after).
Proof.
 intro Run;destruct Run as[s actor operation key action scheduler At Select Free Physical|
  s actor operation key scheduler At Pending Physical|
  s actor operation key cell reply At Pending Cell Answer];intro Different;cbn[machine advanced].
 - destruct(chosen s actor operation key action Select)as[Calls Ready].
   eapply SourcePromiseConcreteRecordStep.foreign_invoke;[exact Different|exact Calls|exact Free|exact Ready|exact Physical].
 - eapply SourcePromiseConcreteRecordStep.foreign_tick;exact Physical.
 - eapply SourcePromiseCallerForeign.returned;[exact Different|exact Pending|exact Cell|exact Answer].
Qed.
Theorem observer_frames before actor after observer:Step before actor after->observer<>actor->
 controls after observer=controls before observer /\
 SourcePromiseCallerScheduler.pending(machine after)observer=SourcePromiseCallerScheduler.pending(machine before)observer /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(machine after))observer=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(machine before))observer.
Proof.
 intros Run Different;pose proof(foreign before actor after observer Run Different)as Foreign.
 split.
 - destruct Run;cbn[controls advanced];apply put_other;exact Different.
 - split.
   + eapply SourcePromiseCallerForeign.pending;exact Foreign.
   + eapply SourcePromiseCallerPhaseFrame.caller;exact Foreign.
Qed.
Theorem valid before actor after:Step before actor after->
 SourceInstallCallerControl.Valid SourceParallelInstallBody.Packet(SourcePromiseCallerScheduler.project(machine before))->
 SourceInstallCallerControl.Valid SourceParallelInstallBody.Packet(SourcePromiseCallerScheduler.project(machine after)).
Proof. intros Run Before;eapply SourcePromiseCallerScheduler.valid_step;[eapply actual;exact Run|exact Before]. Qed.
Theorem waiting_origin before actor after:Step before actor after->
 (exists operation key,controls before actor=Invoke operation key /\ controls after actor=Waiting operation key) \/
 (exists operation key,controls before actor=Waiting operation key /\ controls after actor=Waiting operation key) \/
 (exists operation key reply,controls before actor=Waiting operation key /\ controls after actor=Replied operation key reply).
Proof.
 intro Run;destruct Run.
 - left;exists operation,key;split;[exact H|apply put_same].
 - right;left;exists operation,key;split;[exact H|apply put_same].
 - right;right;exists operation,key,reply;split;[exact H|apply put_same].
Qed.
Inductive Runs:State->State->Prop:=
 |done:forall s,Runs s s
 |more:forall s actor mid out,Step s actor mid->Runs mid out->Runs s out.
Theorem projected before after:Runs before after->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(machine before)(machine after).
Proof.
 intro Run;induction Run.
 - constructor.
 - eapply SourcePromiseCallerScheduler.more;[eapply actual;exact H|exact IHRun].
Qed.
End Program.
End SourcePromiseSelectedRecordInstructions.
