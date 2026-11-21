(** Full diagnostic counterpart of the ordered source commit loop. Each
    delivered index executes the actual worker and prediction guard; no
    supplied result or success certificate is an input. IO delivery and
    promise publication provenance remain separate runtime obligations. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceIndex SourceIndexDelta SourceRecordInstall SourcePins CachedInstallDriver
 SourceParallelCommit SourceDiagnosticResult SourceDiagnosticFailure SourceDiagnosticComplete SourceDiagnosticInstallFold
 SourceDiagnosticWorkerResult SourceDiagnosticRecordCommit SourceDriverDiagnostic SourceCheckError ScanTypes ScanDecimalRender.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticParallelCommit.
Module P:=SourceParallelCommit.
Module R:=SourceDiagnosticResult.
Module F:=SourceDiagnosticFailure.
Module W:=SourceDiagnosticWorkerResult.
Module D:=CachedInstallDriver.
Inductive Outcome:=Verdict:F.Result D.Accumulator->Outcome|Mispredicted:nat->nat->P.Mismatch->Outcome.
Definition erase result:=match result with
 |Verdict r=>P.Verdict(F.eraseResult r)|Mispredicted k i reason=>P.Mispredicted k i reason end.
Definition reason_text reason:=ScanTypes.bytes(match reason with
 |P.PredictedCounter=>"a predicted counter did not match"%string
 |P.MissingResult=>"no install result"%string|P.ResultIndex=>"a mismatched install result"%string
 |P.PredictedSlot=>"a predicted slot did not match"%string|P.AndPin=>"the `And` pin"%string end).
Definition mismatch k i reason:SourceDriverDiagnostic.Failure:=
 (SourceCheckError.Internal(ScanTypes.bytes("parallel install: "%string)++reason_text reason++
   ScanTypes.bytes(" at record "%string)++ScanDecimalRender.digits k),i).
Definition public result:SourceDriverDiagnostic.Result D.Accumulator:=match result with
 |Verdict r=>SourceDriverDiagnostic.fromCheck r|Mispredicted k i reason=>inl(mismatch k i reason)end.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet).
Variables(ds:list Declaration)(hash:Name->nat)(B:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (slots:SourceDeferredBase.SourceDeferredBase.Slots)(vis:list nat)(replies:list(option nat)).
Fixpoint loop rest k i c fe pend:Outcome:=match rest with
 |[]=>Verdict(inr(D.mkAccumulator i fe pend))
 |d::rest=>match nth_error vis k with
   |Some v=>if v=?c then match nth_error replies k with
     |Some(Some k')=>if k'=?k then
       let r:=W.workerRes mode fuel pins ds hash B slots vis k' in
       if W.goodB ds hash B slots vis k' r then match r with
         |inl error=>Verdict(inl(F.CheckFailure error i))
         |inr(L,Q,vg)=>loop rest(S k)(S i)(c+List.length L)(SourceIndexDelta.pushDelta L Q fe)(SourceRecordInstall.pushPending pend i c vg)
         end
       else if SourcePins.andPinOk d then Mispredicted k i P.PredictedSlot
       else match SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(D.mkAccumulator i fe pend)d with
         |inl error=>Verdict(inl error)|inr _=>Mispredicted k i P.AndPin end
       else Mispredicted k i P.ResultIndex
     |_=>Mispredicted k i P.MissingResult end
     else Mispredicted k i P.PredictedCounter
   |None=>Mispredicted k i P.PredictedCounter end end.
Definition run:=loop ds 0 0 0(SourceIndex.make Env_empty)[].
Theorem loop_erase rest:forall k i c fe pend,erase(loop rest k i c fe pend)=
 P.loop mode fuel pins(R.tag W.missing)ds hash B slots vis replies rest k i c fe pend.
Proof.
 induction rest as[|d rest IH];intros k i c fe pend;[reflexivity|].
 cbn[loop P.loop];destruct(nth_error vis k)as[v|];[|reflexivity].
 destruct(v=?c);[|reflexivity];destruct(nth_error replies k)as[[j|]|];try reflexivity.
 destruct(j=?k);[|reflexivity].
 rewrite <-W.erase,<-W.good_erase.
 destruct(W.goodB ds hash B slots vis j(W.workerRes mode fuel pins ds hash B slots vis j)).
 - destruct(W.workerRes mode fuel pins ds hash B slots vis j)as[error|[[L Q]vg]];[reflexivity|exact(IH _ _ _ _ _)].
 - destruct(SourcePins.andPinOk d);[reflexivity|].
   rewrite <-(SourceDiagnosticRecordCommit.declaration_erase mode fuel pins(D.mkAccumulator i fe pend)d).
   destruct(SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(D.mkAccumulator i fe pend)d);reflexivity.
Qed.
Theorem run_erase:erase run=P.run mode fuel pins(R.tag W.missing)ds hash B slots vis replies.
Proof. apply loop_erase. Qed.
End Program.
Theorem mismatch_code k i reason:SourceDriverDiagnostic.code(mismatch k i reason)=3.
Proof. reflexivity. Qed.
Theorem public_accepted result out:public result=inr out<->result=Verdict(inr out).
Proof.
 destruct result as[r|k i reason];[destruct r|];split;intro Equal;try discriminate;inversion Equal;reflexivity.
Qed.
End SourceDiagnosticParallelCommit.
Print Assumptions SourceDiagnosticParallelCommit.run_erase.
Print Assumptions SourceDiagnosticParallelCommit.public_accepted.
