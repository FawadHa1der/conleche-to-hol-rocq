(** The already successful claimant computes the actual rich worker
    result, resolves its own promise and computes goodB. This factor does
    not claim a fresh record again. Its logical prefix/promise conditions
    remain explicit for the enclosing parallel publication invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDiagnosticInstallPublication SourceDiagnosticPromiseView
 SourceDiagnosticInstallPacket SourceDiagnosticWorkerResult SourceDiagnosticConstructedInstall SourceDiagnosticConstructedParallel
 SourceWorkerSlotPrefix SourcePromiseProtocol SourcePredictionLookup SourcePublishedCommit.
Unset Implicit Arguments.
Module SourceDiagnosticClaimedPacket.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem complete states owner key:0<parts->key<length ds->
 nth_error states key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot)->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot states)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->exists next,
 SourceDiagnosticPromiseView.publish mode fuel pins ds hash parts states owner key=Some next /\
 SourceDiagnosticInstallPublication.packet mode fuel pins ds hash parts states next key=SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key /\
 SourceWorkerSlotPrefix.EqualBefore(S key)(SourceDiagnosticPromiseView.snapshot next)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts) /\
 (forall other,other<>key->nth_error next other=nth_error states other).
Proof.
 intros Parts Inside Initial Before.
 destruct(SourceDiagnosticPromiseView.computed_publication mode fuel pins ds hash parts states owner key Parts Inside Initial Before)
 as(next & out & Published & At & Read & Others).
 assert(After:SourceWorkerSlotPrefix.EqualBefore(S key)(SourceDiagnosticPromiseView.snapshot next)(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)).
 { intros other Bound;destruct(Nat.eq_dec other key)as[Equal|Different].
   - subst other;transitivity(Some(SourceDiagnosticWorkerResult.slotOfRes(SourceDiagnosticWorkerResult.workerRes mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
       (SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)(SourcePublishedCommit.counters ds hash parts)key))).
     + exact(SourceDiagnosticPromiseView.observed next key out _ At Read).
     + symmetry;exact(SourceDiagnosticConstructedParallel.publication mode fuel pins ds hash parts Parts key Inside).
   - transitivity(nth_error(SourceDiagnosticPromiseView.snapshot states)other).
     + unfold SourceDiagnosticPromiseView.snapshot;rewrite !nth_error_map,(Others other Different);reflexivity.
     + apply Before;lia. }
 exists next;split;[exact Published|split;[eapply SourceDiagnosticInstallPublication.packet_exact;eassumption|split;assumption]].
Qed.
End Program.
End SourceDiagnosticClaimedPacket.
Print Assumptions SourceDiagnosticClaimedPacket.complete.
