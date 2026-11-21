(** Integrated scheduler execution with total ghost reply instrumentation
    and arbitrary worker delivery steps. The two histories are matched
    by construction, so once-ready delivery needs no matching-history premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePublicationScheduler SourceSchedulerReplyInstrumentation
 SourceSchedulerReplyMailbox SourceSchedulerReplySteps SourceSchedulerReadyDelivery
 SourceSchedulerCallsiteState SourceTypedRefProtocol SourceDependencyGraph SourceInstallDependencyCounts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerDeliveredExecution.
Section Payload.
Context(V:Type).
Record State:=mkState{program:SourcePublicationScheduler.State V;mailbox:SourceSchedulerReplyMailbox.State}.
Definition initial rows count:=mkState(SourcePublicationScheduler.initial V rows count)(SourceSchedulerReplyMailbox.initial count).
Definition Valid rows n target s:=SourceSchedulerReplyInstrumentation.Valid V rows n target(program s) /\
 SourceSchedulerReplyInstrumentation.Same V(program s)(mailbox s).
Inductive Step rows n target:State->option(SourceTypedRefProtocol.Event nat nat)->option(nat*bool)->State->Prop:=
 |advance:forall s event next mail,SourcePublicationScheduler.Step V rows n target(program s)event next->
   SourceSchedulerReplySteps.Runs(mailbox s)(SourceSchedulerCallsiteState.emit event[])[]mail->
   SourceSchedulerReplyInstrumentation.Same V next mail->Step rows n target s event None(mkState next mail)
 |receive:forall s owner mail key ready,SourceSchedulerReplyMailbox.take owner(mailbox s)=Some(mail,(key,ready))->
   Step rows n target s None(Some(key,ready))(mkState(program s)mail).
Inductive Runs rows n target:State->list(SourceTypedRefProtocol.Event nat nat)->list(nat*bool)->State->Prop:=
 |done:forall s,Runs rows n target s[][]s
 |more:forall s event receipt mid events receipts out,Step rows n target s event receipt mid->
   Runs rows n target mid events receipts out->
   Runs rows n target s(SourceSchedulerCallsiteState.emit event events)(SourceSchedulerReplySteps.emit _ receipt receipts)out.
Theorem can_advance rows n target s event next:Valid rows n target s->
 SourcePublicationScheduler.Step V rows n target(program s)event next->exists out,
 Step rows n target s event None out /\ program out=next.
Proof.
 intros[Before Mirror]Run;destruct(SourceSchedulerReplyInstrumentation.lift V rows n target(program s)(mailbox s)event next Before Mirror Run)
 as[mail[After[Trace Mirrored]]].
 exists(mkState next mail);split;[eapply advance;[exact Run|exact Trace|exact Mirrored]|reflexivity].
Qed.
Theorem one rows n target s event receipt out:Valid rows n target s->Step rows n target s event receipt out->
 Valid rows n target out /\ SourcePublicationScheduler.Runs V rows n target(program s)(SourceSchedulerCallsiteState.emit event[])(program out) /\
 SourceSchedulerReplySteps.Runs(mailbox s)(SourceSchedulerCallsiteState.emit event[])(SourceSchedulerReplySteps.emit _ receipt[])(mailbox out).
Proof.
 intros[Before Mirror]Run;destruct Run as[s event next mail Run Trace Mirrored|s owner mail key ready Take].
 - split;[split;[exact(proj1(SourceSchedulerReplyInstrumentation.step_counter V rows n target _ _ _ Before Run))|exact Mirrored]|split].
   + eapply SourcePublicationScheduler.more;[exact Run|constructor].
   + exact Trace.
 - split;[split;[exact Before|eapply SourceSchedulerReplyInstrumentation.delivery;[exact Mirror|exact Take]]|split;[constructor|]].
   eapply SourceSchedulerReplySteps.more with(event:=None)(receipt:=Some(key,ready));[eapply SourceSchedulerReplySteps.receive;exact Take|constructor].
Qed.
Lemma program_append rows n target s first mid second out:SourcePublicationScheduler.Runs V rows n target s first mid->
 SourcePublicationScheduler.Runs V rows n target mid second out->SourcePublicationScheduler.Runs V rows n target s(first++second)out.
Proof.
 intro Run;induction Run as[s|s event mid events last One Rest IH];intro Tail;[exact Tail|].
 replace(SourceSchedulerCallsiteState.emit event events++second)with(SourceSchedulerCallsiteState.emit event(events++second))by(destruct event;reflexivity).
 eapply SourcePublicationScheduler.more;[exact One|apply IH;exact Tail].
Qed.
Lemma mailbox_append s first replies mid second receipts out:SourceSchedulerReplySteps.Runs s first replies mid->
 SourceSchedulerReplySteps.Runs mid second receipts out->SourceSchedulerReplySteps.Runs s(first++second)(replies++receipts)out.
Proof.
 intro Run;induction Run as[s|s event receipt mid events replies last One Rest IH];intro Tail;[exact Tail|].
 replace(SourceSchedulerReplySteps.emit _ event events++second)with(SourceSchedulerReplySteps.emit _ event(events++second))by(destruct event;reflexivity).
 replace(SourceSchedulerReplySteps.emit _ receipt replies++receipts)with(SourceSchedulerReplySteps.emit _ receipt(replies++receipts))by(destruct receipt;reflexivity).
 eapply SourceSchedulerReplySteps.more;[exact One|apply IH;exact Tail].
Qed.
Theorem projection rows n target s events receipts out:Runs rows n target s events receipts out->Valid rows n target s->
 Valid rows n target out /\ SourcePublicationScheduler.Runs V rows n target(program s)events(program out) /\
 SourceSchedulerReplySteps.Runs(mailbox s)events receipts(mailbox out).
Proof.
 intro Run;induction Run as[s|s event receipt mid events receipts out First Rest IH];intro Before.
 - split;[exact Before|split;constructor].
 - destruct(one rows n target s event receipt mid Before First)as[Mid[Program Mail]].
   destruct(IH Mid)as[After[ProgramTail MailTail]];split;[exact After|split].
   + replace(SourceSchedulerCallsiteState.emit event events)with(SourceSchedulerCallsiteState.emit event[]++events)by(destruct event;reflexivity).
     eapply program_append;[exact Program|exact ProgramTail].
   + replace(SourceSchedulerCallsiteState.emit event events)with(SourceSchedulerCallsiteState.emit event[]++events)by(destruct event;reflexivity).
     replace(SourceSchedulerReplySteps.emit _ receipt receipts)with(SourceSchedulerReplySteps.emit _ receipt[]++receipts)by(destruct receipt;reflexivity).
     eapply mailbox_append;[exact Mail|exact MailTail].
Qed.
Theorem initialized rows n target count:Valid rows n target(initial rows count).
Proof. apply SourceSchedulerReplyInstrumentation.initialized. Qed.
Theorem ready_once hash base gate ds jobs target events receipts out first second i j:
 Runs(SourceDependencyGraph.run hash base gate ds jobs)(length ds)target
  (initial(SourceDependencyGraph.run hash base gate ds jobs)(SourceInstallDependencyCounts.value hash base gate ds target))events receipts out->
 nth_error receipts first=Some(i,true)->nth_error receipts second=Some(j,true)->first=second.
Proof.
 intros Run First Second;destruct(projection _ _ _ _ _ _ _ Run(initialized _ _ _ _))as[After[Program Mail]].
 exact(SourceSchedulerReadyDelivery.once V hash base gate ds jobs target events(program out)receipts(mailbox out)
  first second i j Program Mail First Second).
Qed.
End Payload.
End SourceSchedulerDeliveredExecution.
Print Assumptions SourceSchedulerDeliveredExecution.can_advance.
Print Assumptions SourceSchedulerDeliveredExecution.ready_once.
