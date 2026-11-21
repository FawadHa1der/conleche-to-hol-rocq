(** Every verdict of the actual finite commit-loop control flow is the
    exact serial install fold, both for acceptance and first rejection.
    Misprediction branches remain explicit outcomes until prediction and
    native observation provenance establish they are unreachable. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelCommit SourceDiagnosticInstallFold SourceDiagnosticComplete SourceDiagnosticFailure SourcePredictionLookup SourceBaseBuilder BlockInstall SourceIndex SourceIndexBelow SourceIndexDelta SourceDeferredBase
 SourceDeferredView SourceRecordInstall SourceDiagnosticWorkerResult SourceDiagnosticWorkerCommit SourceDiagnosticParallelCommit SourcePins
 CachedPending CachedInstallDriver.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticParallelExact.
Import BlockInstallation SourceParallelCommit SourceRecordInstall SourceDiagnosticWorkerResult SourceDiagnosticParallelCommit.
Theorem and_first immediate p d:SourcePins.andPinOk d=false->
 SourceDiagnosticInstallFold.declStep immediate p d=inl(SourceDiagnosticFailure.AndPinFailure(CachedInstallDriver.position p)).
Proof. intro Pin;unfold SourceDiagnosticInstallFold.declStep;rewrite Pin;reflexivity. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet).
Variables(ds:list Declaration)(hash:Name->nat)(B:SourceDeferredBase.BaseIdx)(slots:SourceDeferredBase.Slots)(vis:list nat).
Variable replies:list(option nat).
Hypothesis Injective:SourceDeferredBase.BaseInj hash B.
Theorem matches rest:forall k i c fe pend result,
 skipn k ds=rest->SourceIndex.visibleBelow fe=c->SourceIndexBelow.Below fe->SourceDeferredView.Agrees hash B slots fe->
 loop mode fuel pins ds hash B slots vis replies rest k i c fe pend=Verdict result->
 SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)rest(CachedInstallDriver.mkAccumulator i fe pend)=result.
Proof.
 induction rest as[|d rest IH];intros k i c fe pend result Suffix Counter Below Agree Run.
 - injection Run;intro;subst result;reflexivity.
 - subst c;cbn[loop]in Run.
   destruct(nth_error vis k)as[v|]eqn:AtV;[|discriminate].
   destruct(v=?SourceIndex.visibleBelow fe)eqn:MatchV;[|discriminate];apply Nat.eqb_eq in MatchV;subst v.
   destruct(nth_error replies k)as[[k'|]|]eqn:Reply;try discriminate.
   destruct(k'=?k)eqn:MatchK;[|discriminate];apply Nat.eqb_eq in MatchK;subst k'.
   assert(Record:nth_error ds k=Some d).
   { rewrite<-(suffix_head Declaration ds k),Suffix;reflexivity. }
   destruct(goodB ds hash B slots vis k(workerRes mode fuel pins ds hash B slots vis k))eqn:Good.
   + pose proof(SourceDiagnosticWorkerCommit.exact_step mode fuel pins ds hash B slots vis k d fe i pend Record AtV Below Agree Good)as Step.
     destruct(workerRes mode fuel pins ds hash B slots vis k)as[e|[[L Q]vg]]eqn:Worker.
     * injection Run;intro;subst result;cbn[SourceDiagnosticInstallFold.install];rewrite Step;reflexivity.
     * assert(GoodWorker:goodB ds hash B slots vis k(workerRes mode fuel pins ds hash B slots vis k)=true)
         by(rewrite Worker;exact Good).
       destruct(SourceDiagnosticWorkerCommit.accepted mode fuel pins ds hash B slots vis k d fe i pend L Q vg
         Record AtV Injective Below Agree GoodWorker Worker)as[Accepted[NextBelow NextAgree]].
       cbn[SourceDiagnosticInstallFold.install];rewrite Accepted.
       apply(IH(S k)(S i)(SourceIndex.visibleBelow fe+length L));try assumption.
       -- rewrite suffix_next,Suffix;reflexivity.
       -- apply SourceIndexDelta.delta_counter.
   + destruct(SourcePins.andPinOk d)eqn:Pin;[discriminate|].
     rewrite(and_first(SourceDiagnosticComplete.step mode fuel pins)(CachedInstallDriver.mkAccumulator i fe pend)d Pin)in Run.
     injection Run;intro;subst result;cbn[SourceDiagnosticInstallFold.install].
     rewrite(and_first(SourceDiagnosticComplete.step mode fuel pins)(CachedInstallDriver.mkAccumulator i fe pend)d Pin);reflexivity.
Qed.
Theorem run_result result:run mode fuel pins ds hash B slots vis replies=Verdict result->
 SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)ds CachedInstallDriver.initial=result.
Proof.
 intro Run;apply(matches ds 0 0 0(SourceIndex.make Env_empty)[]result);
 [reflexivity|reflexivity|apply SourceIndexBelow.initial|apply SourceDeferredView.initial|exact Run].
Qed.
End Program.
Theorem actual mode fuel pins ds hash parts slots vis replies result:
 run mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)slots vis replies=Verdict result->
 SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)ds CachedInstallDriver.initial=result.
Proof.
 apply run_result;unfold SourcePredictionLookup.actual,SourcePredictionLookup.base;apply SourceBaseBuilder.direct_base_injective.
Qed.
End SourceDiagnosticParallelExact.
Print Assumptions SourceDiagnosticParallelExact.matches.
Print Assumptions SourceDiagnosticParallelExact.run_result.
Print Assumptions SourceDiagnosticParallelExact.actual.
