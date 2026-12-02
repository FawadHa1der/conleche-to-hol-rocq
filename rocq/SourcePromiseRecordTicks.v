(** Every actual protocol tick is an allowed interleaving of the
    suspended literal record call, preserving its real pending-call slot. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseRecordCall SourcePromiseCallerScheduler SourcePromiseCallerPhysical
 SourcePromiseCallerForeign SourcePromisePublishTicksFrame SourcePromisePublishFootprint SourcePromiseFineSchedulerExecution
 SourceParallelInstallBody SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefTickRuns SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseRecordTicks.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat)(command:SourcePromiseRecordCall.Command).
Theorem history raw events last:SourceTypedRefTickRuns.Runs(SourceInstallRecordState.RecordState SourceParallelInstallBody.Packet)bool raw events last->forall s cell,
 SourcePromiseCallerPhysical.Valid ds hash base gate jobs s->nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key=Some cell->SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell=raw->SourcePromiseCallerScheduler.pending s owner=Some key->
 exists out after,SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state s(SourcePromiseRecordCall.Waiting command))(SourcePromiseRecordCall.state out(SourcePromiseRecordCall.Waiting command)) /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared out))key=Some after /\ SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet after=last /\ SourcePromiseCallerScheduler.pending out=SourcePromiseCallerScheduler.pending s /\ SourcePromisePublishFootprint.Frame s out.
Proof.
 intro Run;induction Run as[raw|raw actor event mid events last Tick Rest IH];intros s cell Valid At Reference Pending.
 - exists s,cell;split;[constructor|split;[exact At|split;[exact Reference|split;[reflexivity|apply SourcePromisePublishFootprint.same]]]].
 - rewrite<-Reference in Tick;destruct(SourcePromisePublishTicksFrame.one mode fuel pins ds hash parts base gate jobs owner key s cell actor mid event Valid At Tick)
 as[next[value[First[Found[Ref[PendingFirst Frame1]]]]]].
   assert(NextValid:SourcePromiseCallerPhysical.Valid ds hash base gate jobs next)by(eapply SourcePromiseCallerPhysical.step;[eapply SourcePromiseCallerForeign.actual;exact First|exact Valid]).
   assert(NextPending:SourcePromiseCallerScheduler.pending next owner=Some key)by(rewrite PendingFirst;exact Pending).
   destruct(IH next value NextValid Found Ref NextPending)as[out[after[Tail[Final[ReferenceLast[PendingLast Frame2]]]]]].
   exists out,after;split.
   + eapply SourcePromiseRecordCall.more;[eapply SourcePromiseRecordCall.interleave;[eapply SourcePromiseCallerForeign.actual;exact First|exact Pending|exact NextPending|eapply SourcePromiseCallerForeign.shared;exact First]|exact Tail].
   + split;[exact Final|split;[exact ReferenceLast|split;[rewrite PendingLast;exact PendingFirst|eapply SourcePromisePublishFootprint.append;eassumption]]].
Qed.
End Program.
End SourcePromiseRecordTicks.
