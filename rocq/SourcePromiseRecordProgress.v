(** Construct a complete literal peekDone or tryTake in the initialized
    caller machine. Missing entries take their actual branch. Existing
    entries invoke, execute finite real ticks, and consume the returned reply.
    Only the caller's free pending slot is an entry condition. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseRecordCall SourcePromiseRecordEntry SourcePromiseRecordTicks SourcePromiseRecordProtocol
 SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromiseClaimAcquired SourcePromiseFineSchedulerExecution
 SourcePromisePublishFootprint SourceInstallCallerControl SourceInstallPublicationControl SourceInstallRecordState
 SourceParallelInstallBody SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseRecordProgress.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Lemma append before middle after:
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key before middle->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key middle after->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key before after.
Proof. intro Prefix;induction Prefix;intro Suffix;[exact Suffix|eapply SourcePromiseRecordCall.more;[exact H|apply IHPrefix;exact Suffix]]. Qed.
Theorem consume before command cell answer:
 SourcePromiseCallerScheduler.pending before owner=Some key->nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))key=Some cell->
 SourcePromiseRecordProtocol.Reply owner command(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)answer->
 SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Waiting command))(SourcePromiseRecordCall.state(SourcePromiseCallerScheduler.resumed before owner)(SourcePromiseRecordCall.Done answer)).
Proof. intros Pending At Reply;inversion Reply;subst;[eapply SourcePromiseRecordCall.peek_returned|eapply SourcePromiseRecordCall.take_returned];eassumption. Qed.
Theorem complete before command:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->SourcePromiseCallerScheduler.pending before owner=None->exists after answer,
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin command))(SourcePromiseRecordCall.state after(SourcePromiseRecordCall.Done answer)) /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\ SourcePromiseCallerScheduler.pending after owner=None /\ SourcePromisePublishFootprint.Frame before after.
Proof.
 intros Prefix Free;destruct(nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))key)as[cell|]eqn:At.
 - destruct(SourcePromiseRecordEntry.complete mode fuel pins ds hash parts base gate jobs owner key before command cell Prefix Free At)
   as(start & next & value & Invoke & Invoked & NextAt & Pending & Waiting & Good & Frame1).
   destruct(SourcePromiseRecordProtocol.complete command owner(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet next)value Good Waiting)as[events[raw[answer[Ticks Reply]]]].
   pose proof(SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate jobs start Invoked)as Valid.
   destruct(SourcePromiseRecordTicks.history mode fuel pins ds hash parts base gate jobs owner key command _ _ _ Ticks start next Valid NextAt eq_refl Pending)
   as(finished & last & Calls & LastAt & Reference & SamePending & Frame2).
   assert(Finish:SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state finished(SourcePromiseRecordCall.Waiting command))(SourcePromiseRecordCall.state(SourcePromiseCallerScheduler.resumed finished owner)(SourcePromiseRecordCall.Done answer))).
   { eapply consume;[rewrite SamePending;exact Pending|exact LastAt|rewrite Reference;exact Reply]. }
   assert(Whole:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin command))(SourcePromiseRecordCall.state(SourcePromiseCallerScheduler.resumed finished owner)(SourcePromiseRecordCall.Done answer))).
   { eapply SourcePromiseRecordCall.more;[exact Invoke|eapply append;[exact Calls|eapply SourcePromiseRecordCall.more;[exact Finish|constructor]]]. }
   exists(SourcePromiseCallerScheduler.resumed finished owner),answer;split;[exact Whole|split].
   + eapply SourcePromiseClaimAcquired.append;[exact Prefix|exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Whole)].
   + split;[apply SourceInstallCallerControl.same|eapply SourcePromisePublishFootprint.append;[exact Frame1|eapply SourcePromisePublishFootprint.append;[exact Frame2|apply SourcePromisePublishFootprint.resumed]]].
 - exists before,(SourcePromiseRecordCall.absent command);split.
   + eapply SourcePromiseRecordCall.more;[apply SourcePromiseRecordCall.missing;exact At|constructor].
   + split;[exact Prefix|split;[exact Free|apply SourcePromisePublishFootprint.same]].
Qed.
End Program.
End SourcePromiseRecordProgress.
