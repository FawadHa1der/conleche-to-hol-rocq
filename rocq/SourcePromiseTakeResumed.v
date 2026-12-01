(** Returning true from the literal claim consumes the pending record
    operation; later checking and publication reuse that same caller. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseRecordCall SourceInstallCallerControl.
Unset Implicit Arguments.
Module SourcePromiseTakeResumed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Returned s:=match SourcePromiseRecordCall.control s with
 |SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)=>SourcePromiseCallerScheduler.pending(SourcePromiseRecordCall.machine s)owner=None
 |_=>True end.
Theorem one before after:SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key before after->Returned before->Returned after.
Proof.
 intro Run;destruct Run as[s command Missing|s command cell next event scheduler Free Selected Call Physical Records|
 s out command Actual Before After Foreign|s cell value Pending At Reply|s cell answer Pending At Reply];intro Prior;try exact I.
 - destruct command;exact I.
 - destruct answer;[apply SourceInstallCallerControl.same|exact I].
Qed.
Theorem history before after:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key before after->Returned before->Returned after.
Proof. intro Run;induction Run;intro Prior;[exact Prior|apply IHRun;eapply one;eassumption]. Qed.
Theorem actual before after:
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state after(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseCallerScheduler.pending after owner=None.
Proof. intro Run;exact(history _ _ Run I). Qed.
End Program.
End SourcePromiseTakeResumed.
