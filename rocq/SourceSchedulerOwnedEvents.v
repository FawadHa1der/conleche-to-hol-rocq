(** Merging source cursor history with the claim controller's completed
    installations preserves event uniqueness. No independent uniqueness
    oracle is required for either source projection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceInstallOwnershipHistory SourceInstallClaimOwnership
 SourceSchedulerEventPartition SourceSchedulerCursorHistory SourceSchedulerCursorCalls
 SourceTypedRefProtocol SourceTypedRefRestrictedHistory.
Unset Implicit Arguments.
Module SourceSchedulerOwnedEvents.
Module O:=SourceInstallClaimOwnership.
Module I:=SourceInstallOwnershipHistory.
Module E:=SourceSchedulerEventPartition.
Module H:=SourceSchedulerCursorHistory.
Module C:=SourceSchedulerCursorCalls.
Module P:=SourceTypedRefProtocol.
Module R:=SourceTypedRefRestrictedHistory.
Theorem distinct V n cursorTrace cursorOut installs released events:
 R.Runs(C.claim n)(P.initial 0)cursorTrace cursorOut->
 I.Runs V(O.initial V n)nil installs released->
 E.cursors events=H.records cursorTrace->E.publications events=rev released->NoDup events.
Proof.
 intros Cursor Installs CursorProjection InstallProjection.
 eapply E.with_cursor_history;[exact Cursor|exact CursorProjection|].
 rewrite InstallProjection;apply NoDup_rev;eapply I.initialized;exact Installs.
Qed.
End SourceSchedulerOwnedEvents.
Print Assumptions SourceSchedulerOwnedEvents.distinct.
