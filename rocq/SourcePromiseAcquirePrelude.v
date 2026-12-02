(** Literal commit acquisition prefix: peek first, claim only after
    a None reply, then select the timed self-install or waitDone branch.
    This control contains actual record-call instructions; it does not yet
    execute either selected tail or the enclosing commit/report loop.
    The owner is the runtime protocol actor, independent of any live-array
    display lane used by the later installTimed call. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseRecordCall SourcePromiseRecordProgress
 SourcePromiseRecordCallerState SourcePromiseClaimAcquired SourcePromisePublishFootprint SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromiseAcquirePrelude.
Inductive Result:=Available(packet:SourceParallelInstallBody.Packet)|SelfInstall|WaitDone.
Inductive Control:=Reading(call:SourcePromiseRecordCall.Control)|Taking(call:SourcePromiseRecordCall.Control)|Done(result:Result).
Record State:=state{machine:SourcePromiseCallerScheduler.State;control:Control}.
Definition reading s:=state(SourcePromiseRecordCall.machine s)(Reading(SourcePromiseRecordCall.control s)).
Definition taking s:=state(SourcePromiseRecordCall.machine s)(Taking(SourcePromiseRecordCall.control s)).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Inductive Step:State->State->Prop:=
 |read_step:forall before after,SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key before after->Step(reading before)(reading after)
 |take_step:forall before after,SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key before after->Step(taking before)(taking after)
 |available:forall s packet,Step(state s(Reading(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Peeked(Some packet)))))(state s(Done(Available packet)))
 |absent:forall s,Step(state s(Reading(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Peeked None))))(state s(Taking(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take)))
 |claimed:forall s answer,Step(state s(Taking(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken answer))))(state s(Done(if answer then SelfInstall else WaitDone))).
Inductive Runs:State->State->Prop:=done:forall s,Runs s s|more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Lemma append before middle after:Runs before middle->Runs middle after->Runs before after.
Proof. intro Prefix;induction Prefix;intro Suffix;[exact Suffix|eapply more;[exact H|apply IHPrefix;exact Suffix]]. Qed.
Theorem read_lift before after:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key before after->Runs(reading before)(reading after).
Proof. intro Run;induction Run;[constructor|eapply more;[apply read_step;exact H|exact IHRun]]. Qed.
Theorem take_lift before after:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key before after->Runs(taking before)(taking after).
Proof. intro Run;induction Run;[constructor|eapply more;[apply take_step;exact H|exact IHRun]]. Qed.
Theorem one before after:Step before after->machine after=machine before \/ SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs(machine before)(machine after).
Proof. intro Run;destruct Run;try(left;reflexivity);eapply SourcePromiseRecordCall.projected;eassumption. Qed.
Theorem actual before after:Runs before after->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(machine before)(machine after).
Proof.
 intro Run;induction Run;[constructor|].
 destruct(one _ _ H)as[Same|Actual];[rewrite<-Same;exact IHRun|eapply SourcePromiseCallerScheduler.more;[exact Actual|exact IHRun]].
Qed.
Definition History before s:=match control s with
 |Reading call=>SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek))(SourcePromiseRecordCall.state(machine s)call)
 |Taking call=>exists observed,
   SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek))(SourcePromiseRecordCall.state observed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Peeked None))) /\
   SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state observed(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))(SourcePromiseRecordCall.state(machine s)call)
 |Done(Available packet)=>SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek))(SourcePromiseRecordCall.state(machine s)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Peeked(Some packet))))
 |Done SelfInstall=>exists observed,
   SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek))(SourcePromiseRecordCall.state observed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Peeked None))) /\
   SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state observed(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))(SourcePromiseRecordCall.state(machine s)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))
 |Done WaitDone=>exists observed,
   SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek))(SourcePromiseRecordCall.state observed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Peeked None))) /\
   SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state observed(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))(SourcePromiseRecordCall.state(machine s)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken false)))end.
Theorem history_one start before after:Step before after->History start before->History start after.
Proof.
 intro Run;destruct Run as[before after Read|before after Take|s packet|s|s answer];cbn[History reading taking machine control];intro Prior.
 - destruct before as[b bc],after as[a ac];cbn[SourcePromiseRecordCall.machine SourcePromiseRecordCall.control]in *.
   eapply SourcePromiseRecordProgress.append;[exact Prior|eapply SourcePromiseRecordCall.more;[exact Read|constructor]].
 - destruct before as[b bc],after as[a ac];cbn[SourcePromiseRecordCall.machine SourcePromiseRecordCall.control]in *.
   destruct Prior as[observed[Read Prefix]];exists observed;split;[exact Read|eapply SourcePromiseRecordProgress.append;[exact Prefix|eapply SourcePromiseRecordCall.more;[exact Take|constructor]]].
 - exact Prior.
 - exists s;split;[exact Prior|constructor].
 - destruct answer;exact Prior.
Qed.
Theorem history start before after:Runs before after->History start before->History start after.
Proof. intro Run;induction Run;intro Prior;[exact Prior|apply IHRun;eapply history_one;eassumption]. Qed.
Theorem selected before after result:Runs(state before(Reading(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek)))(state after(Done result))->History before(state after(Done result)).
Proof. intro Run;eapply history;[exact Run|constructor]. Qed.
Theorem complete before:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->SourcePromiseCallerScheduler.pending before owner=None->exists after result,
 Runs(state before(Reading(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek)))(state after(Done result)) /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 SourcePromiseCallerScheduler.pending after owner=None /\ SourcePromisePublishFootprint.Frame before after /\ History before(state after(Done result)).
Proof.
 intros Prefix Free.
 destruct(SourcePromiseRecordProgress.complete mode fuel pins ds hash parts base gate jobs owner key before SourcePromiseRecordCall.Peek Prefix Free)
 as(observed & reply & Read & ReadPrefix & ReadFree & ReadFrame).
 destruct(SourcePromiseRecordCallerState.kind mode fuel pins ds hash parts base gate jobs owner key SourcePromiseRecordCall.Peek _ _ _ Read)as[result Equal];subst reply.
 destruct result as[packet|].
 - assert(Run:Runs(state before(Reading(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek)))(state observed(Done(Available packet)))).
   { eapply append;[exact(read_lift _ _ Read)|eapply more;[apply available|constructor]]. }
   exists observed,(Available packet);split;[exact Run|split;[exact ReadPrefix|split;[exact ReadFree|split;[exact ReadFrame|exact(selected _ _ _ Run)]]]].
 - destruct(SourcePromiseRecordProgress.complete mode fuel pins ds hash parts base gate jobs owner key observed SourcePromiseRecordCall.Take ReadPrefix ReadFree)
   as(after & reply & Take & TakePrefix & TakeFree & TakeFrame).
   destruct(SourcePromiseRecordCallerState.kind mode fuel pins ds hash parts base gate jobs owner key SourcePromiseRecordCall.Take _ _ _ Take)as[answer Equal];subst reply.
   assert(Run:Runs(state before(Reading(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek)))(state after(Done(if answer then SelfInstall else WaitDone)))).
   { eapply append;[exact(read_lift _ _ Read)|eapply more;[apply absent|]].
     eapply append;[exact(take_lift _ _ Take)|eapply more;[apply claimed|constructor]]. }
   exists after,(if answer then SelfInstall else WaitDone);split;[exact Run|split;[exact TakePrefix|split;[exact TakeFree|split;[eapply SourcePromisePublishFootprint.append;[exact ReadFrame|exact TakeFrame]|exact(selected _ _ _ Run)]]]].
Qed.
End Program.
End SourcePromiseAcquirePrelude.
