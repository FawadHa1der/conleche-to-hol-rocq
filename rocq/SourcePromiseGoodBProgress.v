(** Complete actual goodB reads from their proved finite read bound.
    The bound is derived from the reached checker's output width and original
    prediction, and each continuation consumes the actual returned slot. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseCallerGoodB SourcePromiseGoodBInstruction SourcePromiseCallerScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFineGlobalExecution SourcePromiseFinePhase SourcePromiseSlotProgram
 SourcePromiseSlotBounds SourcePromiseCommitReadBounds SourcePromiseLookupAvailable SourcePromiseCallerEvaluation
 SourcePromiseClaimAcquired SourcePromiseCallerReady SourcePromiseFineHistory SourcePromiseInstallerResources
 SourceDiagnosticInstallPacket SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromiseGoodBProgress.
Lemma selected before owner phase:SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourcePromiseCallerGoodB.local before owner phase))owner=phase.
Proof. unfold SourcePromiseCallerGoodB.local,SourcePromiseFineSchedulerExecution.working;cbn[SourcePromiseCallerScheduler.shared SourcePromiseFineSchedulerExecution.workers];unfold SourcePromiseFineGlobalExecution.replace;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma body before owner phase:SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourcePromiseCallerGoodB.local before owner phase))=SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before).
Proof. destruct before as[[body workers]pending];destruct body;reflexivity. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat)(result:SourcePromiseFinePhase.Result).
Theorem queries program:SourcePromiseSlotBounds.Bounded bool(S key)program->forall before,
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.GoodB key result program->
 SourcePromiseLookupAvailable.Before(S key)(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))->
 exists after good,SourcePromiseCallerGoodB.Runs mode fuel pins ds hash parts base gate jobs owner key result before after /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Ready key(SourceDiagnosticInstallPacket.make key result good) /\
 SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before) /\ SourcePromiseCallerScheduler.pending after=SourcePromiseCallerScheduler.pending before.
Proof.
 induction program as[value|index continuation IH];intros Bounded before Phase Available.
 - exists(SourcePromiseCallerGoodB.local before owner(SourcePromiseFinePhase.Ready key(SourceDiagnosticInstallPacket.make key result value))),value;split.
   + eapply SourcePromiseCallerGoodB.query;[rewrite Phase;apply SourcePromiseGoodBInstruction.packet|constructor].
   + split;[apply selected|split;[apply body|reflexivity]].
 - destruct Bounded as[Inside Bound];destruct(Available index Inside)as[answer Read].
   destruct(IH answer(Bound answer)(SourcePromiseCallerGoodB.local before owner(SourcePromiseFinePhase.GoodB key result(continuation answer)))(selected before owner _)Available)
   as(after & good & Run & Final & Body & Pending).
   exists after,good;split.
   + eapply SourcePromiseCallerGoodB.query;[rewrite Phase;eapply SourcePromiseGoodBInstruction.read;exact Read|exact Run].
   + split;[exact Final|split;[rewrite body in Body;exact Body|exact Pending]].
Qed.
Theorem complete before:0<parts->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.GoodB key result(SourcePromiseFinePhase.goodB ds hash parts key result)->
 SourcePromiseLookupAvailable.Before(S key)(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before)))->
 exists after good,SourcePromiseCallerGoodB.Runs mode fuel pins ds hash parts base gate jobs owner key result before after /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after /\
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Ready key(SourceDiagnosticInstallPacket.make key result good) /\
 SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)=SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared before) /\ SourcePromiseCallerScheduler.pending after=SourcePromiseCallerScheduler.pending before /\
 SourceDiagnosticInstallPacket.make key result good=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)))key.
Proof.
 intros Parts Prefix Phase Available.
 destruct(SourcePromiseCallerEvaluation.goodB_width mode fuel pins ds hash parts base gate jobs before owner key result _ Prefix Phase)as[d[At Width]].
 pose proof(SourcePromiseCommitReadBounds.goodB ds hash parts key d result Parts At Width)as Bound.
 destruct(queries _ Bound before Phase Available)as(after & good & Run & Ready & Body & Pending).
 pose proof(SourcePromiseCallerGoodB.actual mode fuel pins ds hash parts base gate jobs owner key result before after Run)as Actual.
 assert(Reached:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after).
 { eapply SourcePromiseClaimAcquired.append;[exact Prefix|exact Actual]. }
 exists after,good;split;[exact Run|split;[exact Actual|split;[exact Reached|split;[exact Ready|split;[exact Body|split;[exact Pending|]]]]]].
 exact(SourcePromiseCallerReady.exact mode fuel pins ds hash parts base gate jobs after after key owner _ Parts Reached(SourcePromiseCallerScheduler.done mode fuel pins ds hash parts base gate jobs after)Ready).
Qed.
End Program.
End SourcePromiseGoodBProgress.
