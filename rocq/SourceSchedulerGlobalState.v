(** One shared scheduler state: publication records, release frames,
    cursor reference and the complete array of count references. The
    per-record view uses actual shared fields and one actual array cell. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourceSchedulerCounterCells SourceSchedulerCounterArrayCalls
 SourceSchedulerDeliveredExecution SourceSchedulerReplyInstrumentation SourcePublicationScheduler
 SourceSchedulerCursorCallsite SourceSchedulerCallsiteState SourceSchedulerLocalCursor
 SourceReleaseFrameLifecycle SourcePublicationFrameHistory SourceInstallPublicationArray SourceInstallPublicationControl.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerGlobalState.
Section Payload.
Context(V:Type).
Record State:=mkState{records:list(SourceInstallPublicationControl.State V);
 frames:list SourceReleaseFrameLifecycle.Slot;cursor:SourceSchedulerLocalCursor.State;counts:list SourceSchedulerCounterCells.Cell;
 publications:list(SourceInstallPublicationArray.Event V);issues:list(nat*nat)}.
Definition initial rows values:=mkState(SourceInstallPublicationArray.initial V(length rows))(SourceReleaseFrameLifecycle.initial rows)SourceSchedulerLocalCursor.initial(SourceSchedulerCounterArrayCalls.initial values)[][] .
Definition passed target s:=existsb(Nat.eqb target)(SourceSchedulerLocalCursor.used(cursor s)).
Definition callsite target s cell:=SourceSchedulerCallsiteState.mkState(SourceSchedulerCounterCells.counter cell)(SourceReleaseFrameLifecycle.mirror(frames s))(issues s)(passed target s).
Definition selected target s cell:=SourceSchedulerCursorCallsite.mkState(cursor s)(callsite target s cell).
Definition program target s cell:=SourcePublicationScheduler.mkState V(records s)(frames s)(selected target s cell)(publications s).
Definition project target s cell:=SourceSchedulerDeliveredExecution.mkState V(program target s cell)(SourceSchedulerCounterCells.mailbox cell).
Definition Valid rows n s:=SourcePublicationFrameHistory.Valid V rows(publications s)(records s)(frames s)(issues s) /\
 SourceSchedulerLocalCursor.Valid n(cursor s) /\ SourceSchedulerCounterArrayCalls.Valid(counts s) /\ length(counts s)=n.
Theorem passed_member target s:passed target s=true<->In target(SourceSchedulerLocalCursor.used(cursor s)).
Proof.
 unfold passed;rewrite existsb_exists;split.
 - intros[value[Member Equal]];apply Nat.eqb_eq in Equal;subst value;exact Member.
 - intro Member;exists target;split;[exact Member|apply Nat.eqb_refl].
Qed.
Theorem initialized rows values:Valid rows(length values)(initial rows values).
Proof.
 split;[apply SourcePublicationFrameHistory.initialized|split;[apply SourceSchedulerLocalCursor.initialized|split;[apply SourceSchedulerCounterArrayCalls.initialized|]]].
 cbn[initial counts];unfold SourceSchedulerCounterArrayCalls.initial;apply map_length.
Qed.
Theorem projected rows n target s cell:Valid rows n s->nth_error(counts s)target=Some cell->
 SourceSchedulerDeliveredExecution.Valid V rows n target(project target s cell).
Proof.
 intros[History[Cursor[Cells Size]]]At;split.
 - split.
   + split;[exact History|reflexivity].
   + split;[exact Cursor|apply passed_member].
 - exact(proj1(SourceSchedulerCounterArrayCalls.member(counts s)target cell Cells At)).
Qed.
Theorem initial_projection rows values target value:nth_error values target=Some value->
 exists cell,nth_error(counts(initial rows values))target=Some cell /\
 project target(initial rows values)cell=SourceSchedulerDeliveredExecution.initial V rows value.
Proof.
 intro At;exists(SourceSchedulerCounterCells.initial value);split.
 - cbn[initial counts];unfold SourceSchedulerCounterArrayCalls.initial;rewrite nth_error_map,At;reflexivity.
 - unfold project,program,selected,callsite,passed;cbn[initial records frames cursor publications issues SourceSchedulerLocalCursor.initial SourceSchedulerLocalCursor.used existsb].
   rewrite SourceReleaseFrameLifecycle.initial_mirror;reflexivity.
Qed.
End Payload.
End SourceSchedulerGlobalState.
Print Assumptions SourceSchedulerGlobalState.projected.
Print Assumptions SourceSchedulerGlobalState.initial_projection.
