(** Heartbeats, acquisitions and failures belong to one shared history.
    Every observed packet retains the endpoint of its actual acquisition. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseReportedInterpreter SourcePromiseCommitState
 SourcePromiseSchedulerExecution SourcePromiseSchedulerTraceJoin SourcePromiseFullCaller SourcePromiseAcceptedTrace.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseReportedHistory.
Module R:=SourcePromiseReportedInterpreter.
Module C:=SourcePromiseCommitState.
Module S:=SourcePromiseSchedulerExecution.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs stride total t0:nat).
Theorem history program before trace after calls result:
 R.Run mode fuel pins ds hash parts base gate jobs stride total t0 program before trace after calls result->
 exists visits,S.Trace mode fuel pins ds hash parts base gate jobs(C.shared before)visits(C.shared after) /\
 forall key packet,In(key,Some packet)calls->SourcePromiseFullCaller.Returned mode fuel pins ds hash parts base gate jobs visits key packet.
Proof.
 intro Actual;induction Actual as[s result|
 key next before prefix mid trace after answer calls result Call Rest IH|
 position d next before prefix events mid suffix after calls result Report Rest IH|
 position d next before visits trace after error Report].
 - exists[C.shared s];split;[constructor|intros key packet Impossible;contradiction].
 - destruct IH as[suffix[Suffix Receipts]].
   pose proof Call as Details;destruct Details as(selfPacket & tFirst & ts & te & tLast & Prefix & Acquired).
   destruct(SourcePromiseSchedulerTraceJoin.append mode fuel pins ds hash parts base gate jobs
    (C.shared before)prefix(C.shared mid)Prefix suffix(C.shared after)Suffix)as[visits[Trace[First Second]]].
   exists visits;split;[exact Trace|intros index packet Member;destruct Member as[Equal|Member]].
   + injection Equal as Key Answer;subst index answer.
     eapply SourcePromiseAcceptedTrace.retained;[exact First|].
     eapply SourcePromiseAcceptedTrace.acquired;exact Call.
   + eapply SourcePromiseAcceptedTrace.retained;[exact Second|apply Receipts;exact Member].
 - destruct IH as[tail[Tail Receipts]].
   destruct Report as[Prefix _].
   destruct(SourcePromiseSchedulerTraceJoin.append mode fuel pins ds hash parts base gate jobs
    (C.shared before)prefix(C.shared mid)Prefix tail(C.shared after)Tail)as[visits[Trace[First Second]]].
   exists visits;split;[exact Trace|intros key packet Member].
   eapply SourcePromiseAcceptedTrace.retained;[exact Second|apply Receipts;exact Member].
 - exists visits;split;[exact(proj1 Report)|intros key packet Impossible;contradiction].
Qed.
End Program.
End SourcePromiseReportedHistory.
