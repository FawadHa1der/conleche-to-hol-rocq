(** Preservation for the shared scheduler is derived from the actual
    indexed cell execution and the single cursor/publication histories. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerCounterCellSteps
 SourceSchedulerCounterCells SourceSchedulerCounterArrayCalls SourcePublicationFrameHistory SourceSchedulerLocalCursor ExportRoundsSet.
Unset Implicit Arguments.
Module SourceSchedulerGlobalPreservation.
Section Payload.
Context(V:Type).
Theorem replaced rows n s key cell:SourceSchedulerGlobalState.Valid V rows n s->SourceSchedulerCounterCells.Valid cell->SourceSchedulerGlobalState.Valid V rows n(SourceSchedulerGlobalSteps.replaced V s key cell).
Proof.
 intros[History[Cursor[Cells Size]]]Good;split;[exact History|split;[exact Cursor|split]].
 - apply SourceSchedulerCounterArrayCalls.updated;assumption.
 - cbn[SourceSchedulerGlobalSteps.replaced SourceSchedulerGlobalState.counts];rewrite ExportRoundsSet.size;exact Size.
Qed.
Theorem walked rows n s local:SourceSchedulerGlobalState.Valid V rows n s->SourceSchedulerLocalCursor.Valid n local->SourceSchedulerGlobalState.Valid V rows n(SourceSchedulerGlobalSteps.walked V s local).
Proof. intros[History[_[Cells Size]]]Cursor;split;[exact History|split;[exact Cursor|split;assumption]]. Qed.
Theorem one rows n s event receipt out:SourceSchedulerGlobalState.Valid V rows n s->SourceSchedulerGlobalSteps.Step V rows n s event receipt out->SourceSchedulerGlobalState.Valid V rows n out.
Proof.
 intros Before Run;destruct Before as[History[Cursor[Cells Size]]].
 assert(Before:SourceSchedulerGlobalState.Valid V rows n s)by(split;[exact History|split;[exact Cursor|split;assumption]]).
 destruct Run as[s key event refs frames Publish Activate|s owner raw Call|s owner raw event Tick|
 s owner local key cell after Take At Call|s owner Empty|s owner parent key frames cell after Issue At Call|
 s owner key cell after At Call|s owner key cell after event At Tick|s owner key cell after index ready At Take].
 - split;[eapply SourcePublicationFrameHistory.record;[exact History|exact Publish|exact Activate]|split;[exact Cursor|split;assumption]].
 - apply walked;[exact Before|eapply SourceSchedulerLocalCursor.called;[exact Cursor|exact Call]].
 - apply walked;[exact Before|eapply SourceSchedulerLocalCursor.tick;[exact Cursor|exact Tick]].
 - apply walked;[apply replaced;[exact Before|exact(proj1(SourceSchedulerCounterCellSteps.request owner(Some key)cell after(SourceSchedulerCounterArrayCalls.member _ _ _ Cells At)Call))]|].
   exact(proj1(SourceSchedulerLocalCursor.taken n(SourceSchedulerGlobalState.cursor V s)owner local key Cursor Take)).
 - apply walked;[exact Before|apply SourceSchedulerLocalCursor.skipped;assumption].
 - split;[eapply SourcePublicationFrameHistory.issued;[exact History|exact Issue]|split;[exact Cursor|split]].
   + apply SourceSchedulerCounterArrayCalls.updated;[exact Cells|exact(proj1(SourceSchedulerCounterCellSteps.request owner(Some parent)cell after(SourceSchedulerCounterArrayCalls.member _ _ _ Cells At)Call))].
   + cbn[SourceSchedulerGlobalSteps.released SourceSchedulerGlobalState.counts];rewrite ExportRoundsSet.size;exact Size.
 - apply replaced;[exact Before|exact(proj1(SourceSchedulerCounterCellSteps.request owner None cell after(SourceSchedulerCounterArrayCalls.member _ _ _ Cells At)Call))].
 - apply replaced;[exact Before|exact(proj1(SourceSchedulerCounterCellSteps.advance owner cell after event(SourceSchedulerCounterArrayCalls.member _ _ _ Cells At)Tick))].
 - apply replaced;[exact Before|exact(proj1(SourceSchedulerCounterCellSteps.deliver owner cell after index ready(SourceSchedulerCounterArrayCalls.member _ _ _ Cells At)Take))].
Qed.
Theorem history rows n s events receipts out:SourceSchedulerGlobalSteps.Runs V rows n s events receipts out->SourceSchedulerGlobalState.Valid V rows n s->SourceSchedulerGlobalState.Valid V rows n out.
Proof.
 intro Run;induction Run as[s|s event receipt mid events receipts out First Rest IH];intro Before;[exact Before|].
 apply IH;eapply one;[exact Before|exact First].
Qed.
End Payload.
End SourceSchedulerGlobalPreservation.
Print Assumptions SourceSchedulerGlobalPreservation.history.
