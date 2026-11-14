(** Even anomalous later rounds only retain original pending records and slots. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ScanTypes ExportRoundBuilders ExportRoundsZeroLookup ExportRoundsZero
 ExportRoundsLater ExportRoundsLaterContext ExportRoundsLaterRun ExportRoundsPending.
Import ListNotations ScanTypes ExportRoundsZeroLookup ExportRoundsLater ExportRoundsLaterContext.
Unset Implicit Arguments.
Module ExportRoundsLaterPending.
Theorem step_sub P W G recs ps e s:In e ps->Sub ps(pend s)->Sub ps(pend(step P W G recs e s)).
Proof.
 intros Inside Old;unfold step;destruct(stillBlocked W G s e).
 - eapply sub_append;[exact Old|exact Inside|repeat split].
 - destruct(nth_error recs(ExportRoundsZero.pos e))as[r|];[destruct r|];try exact Old.
   + destruct(ExportRoundBuilders.nameOf Miss(lk P W G s e)r)as[miss|value];[destruct miss|];try exact Old.
     eapply sub_append;[exact Old|exact Inside|repeat split].
   + destruct(ExportRoundBuilders.levelOf Miss(lk P W G s e)r)as[miss|value];[destruct miss|];try exact Old.
     eapply sub_append;[exact Old|exact Inside|repeat split].
   + destruct(ExportRoundBuilders.exprOf Miss Fail(lk P W G s e)r)as[miss|value];[destruct miss|];try exact Old.
     eapply sub_append;[exact Old|exact Inside|repeat split].
Qed.
Theorem run_sub P W G recs ps todo:forall s,incl todo ps->Sub ps(pend s)->Sub ps(pend(runList P W G recs todo s)).
Proof.
 induction todo as[|e es IH];intros s Included Old;[exact Old|];cbn[runList].
 assert(Step:Sub ps(pend(step P W G recs e s)))by(apply step_sub;[apply Included;left;reflexivity|exact Old]).
 destruct(bad(step P W G recs e s));[exact Step|apply IH;[intros x Inside;apply Included;right;exact Inside|exact Step]].
Qed.
Theorem roundR_sub P W c recs ps:Sub ps(pend(roundR P W c recs ps)).
Proof.
 unfold roundR;destruct(empty ps).
 - intros x Impossible;contradiction.
 - unfold go;cbn[skipn];apply run_sub;[apply incl_refl|intros x Impossible;contradiction].
Qed.
Theorem pending P W c recs ps n l e:ExportRoundsPending.PendI recs(length recs)ps n l e->
 ExportRoundsPending.PendI recs(length recs)(pend(roundR P W c recs ps))n l e.
Proof. intro Old;eapply ExportRoundsLaterRun.pending_sub;[exact Old|apply roundR_sub]. Qed.
End ExportRoundsLaterPending.
Print Assumptions ExportRoundsLaterPending.roundR_sub.
Print Assumptions ExportRoundsLaterPending.pending.
