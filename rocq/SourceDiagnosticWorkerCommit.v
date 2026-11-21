(** Reached worker results, computed goodB and actual slot guards provide
    the serial step and preserve the next bounded/agreed worker view. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDiagnosticRecordExact SourceDiagnosticInstallFold SourceDiagnosticComplete BlockInstall SourceIndex SourceIndexBelow SourceIndexDelta SourceDeferredBase
 SourceDeferredView SourceWorkerView SourceRecordInstall SourceDiagnosticRecordCommit SourceDiagnosticWorkerResult
 CachedState CachedPending CachedInstallDriver.
Unset Implicit Arguments.
Module SourceDiagnosticWorkerCommit.
Import BlockInstallation SourceRecordInstall SourceDiagnosticWorkerResult.
Theorem exact_step mode fuel pins ds hash B slots vis k d fe i pend:
 nth_error ds k=Some d->nth_error vis k=Some(SourceIndex.visibleBelow fe)->
 SourceIndexBelow.Below fe->SourceDeferredView.Agrees hash B slots fe->
 goodB ds hash B slots vis k(workerRes mode fuel pins ds hash B slots vis k)=true->
 SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(CachedInstallDriver.mkAccumulator i fe pend)d=
 SourceDiagnosticRecordCommit.commit i fe pend(workerRes mode fuel pins ds hash B slots vis k).
Proof.
 intros Record Counter Below Agree Good.
 destruct(good_spec ds hash B slots vis k _ Good d(SourceIndex.visibleBelow fe)Record Counter)as[Pin Slots].
 rewrite(at_record mode fuel pins ds hash B slots vis k d(SourceIndex.visibleBelow fe)Record Counter).
 apply SourceDiagnosticRecordExact.exact_step;assumption.
Qed.
Theorem accepted mode fuel pins ds hash B slots vis k d fe i pend L Q vg:
 nth_error ds k=Some d->nth_error vis k=Some(SourceIndex.visibleBelow fe)->
 SourceDeferredBase.BaseInj hash B->SourceIndexBelow.Below fe->SourceDeferredView.Agrees hash B slots fe->
 goodB ds hash B slots vis k(workerRes mode fuel pins ds hash B slots vis k)=true->
 workerRes mode fuel pins ds hash B slots vis k=inr(L,Q,vg)->
 SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(CachedInstallDriver.mkAccumulator i fe pend)d=
 inr(CachedInstallDriver.mkAccumulator(S i)(SourceIndexDelta.pushDelta L Q fe)(pushPending pend i(SourceIndex.visibleBelow fe)vg))/\
 SourceIndexBelow.Below(SourceIndexDelta.pushDelta L Q fe)/\
 SourceDeferredView.Agrees hash B slots(SourceIndexDelta.pushDelta L Q fe).
Proof.
 intros Record Counter Injective Below Agree Good Accepted;split.
 - rewrite(exact_step mode fuel pins ds hash B slots vis k d fe i pend Record Counter Below Agree Good),Accepted;reflexivity.
 - split;[apply SourceIndexDelta.delta_below;exact Below|].
   apply SourceDeferredView.commit;try assumption.
   exact(proj2(good_spec ds hash B slots vis k _ Good d(SourceIndex.visibleBelow fe)Record Counter)L Q vg Accepted).
Qed.
End SourceDiagnosticWorkerCommit.
Print Assumptions SourceDiagnosticWorkerCommit.exact_step.
Print Assumptions SourceDiagnosticWorkerCommit.accepted.
