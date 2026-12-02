(** The actual initialized caller history supplies the publishing worker
    behind a returned done packet. Consequently the available acquisition
    branch advances the sequential commit's resolved prefix as well. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerPromiseHistory
 SourcePromiseClaimedScheduler SourcePromiseFineSchedulerExecution SourcePromiseFineSchedulerTrace
 SourcePromiseFineGlobalTrace SourcePromiseFineGlobalInvariant SourcePromiseFineAvailableHistory
 SourcePromiseArrayHistory SourceDeferredPromiseLookup SourceParallelInstallBody SourcePromiseRecordCall
 SourcePromiseClaimAcquired SourcePromiseAcquirePrelude SourcePromiseLookupAvailable
 SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseCallerAvailable.
Module K:=SourcePromiseCallerScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Module B:=SourceParallelInstallBody.
Module D:=SourceDeferredPromiseLookup.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem replied out key cell packet owner:K.Runs mode fuel pins ds hash parts base gate jobs(K.initial ds hash base gate jobs)out->
 nth_error(S.records(K.shared out))key=Some cell->
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference B.Packet cell)owner=
 SourceTypedRefProtocol.Returned(inl(SourceInstallRecordState.Done B.Packet packet))->
 exists answer,D.slot(B.promises(S.body(K.shared out)))key=Some answer.
Proof.
 intros Run At Reply;destruct(K.actual mode fuel pins ds hash parts base gate jobs _ _ Run)as[visits Claimed].
 pose proof(proj1(SourcePromiseClaimedScheduler.history mode fuel pins ds hash parts base gate jobs _ _ _ Claimed))as Shared.
 destruct(SourcePromiseFineSchedulerTrace.initialized mode fuel pins ds hash parts base gate jobs visits(K.shared out)Shared)
 as[history[Global Members]].
 pose proof(SourcePromiseFineGlobalTrace.valid mode fuel pins ds hash parts(length ds)_ _ _ Global
 (SourcePromiseFineGlobalInvariant.initial mode fuel pins ds hash parts(length ds)))as Valid.
 destruct Valid as[Good[Workers[events History]]].
 assert(Size:length(B.promises(S.body(K.shared out)))=length ds).
 { pose proof(proj1(proj2(SourcePromiseArrayHistory.history D.Slot _ _
   (SourcePromiseCallerPromiseHistory.projected mode fuel pins ds hash parts base gate jobs _ _ Run)
   (SourcePromiseArrayHistory.initial D.Slot(length ds)))))as Size.
   change(length(B.promises(S.body(K.shared out)))=length(repeat(SourcePromiseProtocol.SourcePromiseProtocol.initial D.Slot)(length ds)))in Size.
   rewrite repeat_length in Size;exact Size. }
 eapply SourcePromiseFineAvailableHistory.replied;[exact Size|exact History|exact At|exact Reply].
Qed.
Theorem peek owner key before after packet:
 K.Runs mode fuel pins ds hash parts base gate jobs(K.initial ds hash base gate jobs)before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek))
 (SourcePromiseRecordCall.state after(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Peeked(Some packet))))->
 exists answer,D.slot(B.promises(S.body(K.shared after)))key=Some answer.
Proof.
 intros Prefix Call;destruct(SourcePromiseRecordCall.peek_reply mode fuel pins ds hash parts base gate jobs owner key before after packet Call)as[cell[At Reply]].
 eapply replied;[eapply SourcePromiseClaimAcquired.append;[exact Prefix|exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Call)]|exact At|exact Reply].
Qed.
Theorem acquired owner key before after packet:
 K.Runs mode fuel pins ds hash parts base gate jobs(K.initial ds hash base gate jobs)before->
 SourcePromiseAcquirePrelude.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseAcquirePrelude.state before(SourcePromiseAcquirePrelude.Reading(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek)))
 (SourcePromiseAcquirePrelude.state after(SourcePromiseAcquirePrelude.Done(SourcePromiseAcquirePrelude.Available packet)))->
 SourcePromiseLookupAvailable.Before key(B.promises(S.body(K.shared before)))->
 SourcePromiseLookupAvailable.Before(S key)(B.promises(S.body(K.shared after))).
Proof.
 intros Prefix Control Earlier.
 pose proof(SourcePromiseAcquirePrelude.selected mode fuel pins ds hash parts base gate jobs owner key before after(SourcePromiseAcquirePrelude.Available packet)Control)as Read.
 pose proof(peek owner key before after packet Prefix Read)as Own.
 pose proof(SourcePromiseAcquirePrelude.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Control)as Run.
 intros index Inside;destruct(Nat.eq_dec index key)as[Same|Different].
 - subst index;exact Own.
 - apply(SourcePromiseCallerPromiseHistory.available mode fuel pins ds hash parts base gate jobs before after key Prefix Run Earlier index);lia.
Qed.
End Program.
End SourcePromiseCallerAvailable.
Print Assumptions SourcePromiseCallerAvailable.acquired.
