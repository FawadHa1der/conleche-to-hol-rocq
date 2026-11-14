(** Complete successful roundR executions preserve source RRI and pending provenance. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ExportRoundsZero ExportRoundsWindow ExportRoundsLater ExportRoundsLaterContext
 ExportRoundsPending ExportRoundsLaterStep ExportRoundsZeroLookup.
Import ListNotations ExportRoundsLater ExportRoundsLaterContext.
Unset Implicit Arguments.
Module ExportRoundsLaterRun.
Theorem run_inv defaults G P W c recs off ps:
 ChunkCtx defaults G P W c recs off->
 ExportRoundsPending.PendI recs(length recs)ps
  (ExportRoundsZero.names(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
  (ExportRoundsZero.levels(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
  (ExportRoundsZero.expressions(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))->
 forall todo s,incl todo ps->RRI G(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs)ps s->
 bad(runList P W(ExportRoundsWindow.geo W c)recs todo s)=false->
 RRI G(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs)ps(runList P W(ExportRoundsWindow.geo W c)recs todo s).
Proof.
 intros Context Pending todo;induction todo as[|e es IH];intros s Included Inv Good;[exact Inv|].
 cbn[runList]in Good|-*;destruct(bad(step P W(ExportRoundsWindow.geo W c)recs e s))eqn:Step.
 - rewrite Step in Good;discriminate.
 - apply IH;[intros x Inside;apply Included;right;exact Inside| |exact Good].
   eapply ExportRoundsLaterStep.step_inv;[exact Context|exact Pending|apply Included;left;reflexivity|exact Inv|exact Step].
Qed.
Theorem roundR_spec defaults G P W c recs off ps:
 ChunkCtx defaults G P W c recs off->
 ExportRoundsPending.PendI recs(length recs)ps
  (ExportRoundsZero.names(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
  (ExportRoundsZero.levels(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
  (ExportRoundsZero.expressions(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))->
 RRI G(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs)ps(initial W c)->
 bad(roundR P W c recs ps)=false->RRI G(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs)ps(roundR P W c recs ps).
Proof.
 intros Context Pending Inv;unfold roundR;destruct(ExportRoundsZeroLookup.empty ps);[intro;exact Inv|].
 unfold go;cbn[skipn];intro Good;eapply run_inv;[exact Context|exact Pending|apply incl_refl|exact Inv|exact Good].
Qed.
Theorem pending_sub recs p ps ps' n l e:ExportRoundsPending.PendI recs p ps n l e->Sub ps ps'->
 ExportRoundsPending.PendI recs p ps' n l e.
Proof.
 intros Pending Sub x Inside;destruct(Sub x Inside)as[y[Member[Pos[KN[KL[KE Slot]]]]]].
 specialize(Pending y Member);unfold ExportRoundsPending.RecordOK in *;rewrite Pos,KN,KL,KE,Slot;exact Pending.
Qed.
End ExportRoundsLaterRun.
Print Assumptions ExportRoundsLaterRun.roundR_spec.
Print Assumptions ExportRoundsLaterRun.pending_sub.
