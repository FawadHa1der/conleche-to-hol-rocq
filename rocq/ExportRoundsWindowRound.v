(** Actual later-round results provide the good late arrays installed by owners. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ExportRoundsSelector ExportRoundsZero ExportRoundsWindow ExportRoundsLater
 ExportRoundsLaterContext ExportRoundsLaterRun ExportRoundsPending ExportRoundsLate ExportRoundsChunkOffsets
 ExportRoundsWindowInvariant ExportRoundsWindowSelect ExportRoundsWindowContext.
Import ListNotations ExportRoundsSelector ExportRoundsWindowInvariant ExportRoundsWindowSelect.
Unset Implicit Arguments.
Module ExportRoundsWindowRound.
Definition PendOK defaults P c0 c recs ps:=ExportRoundsZero.bad(ExportRoundsZero.round0 defaults P c0 c recs)=false->
 ExportRoundsPending.PendI recs(length recs)ps(ExportRoundsZero.names(ExportRoundsZero.round0 defaults P c0 c recs))
 (ExportRoundsZero.levels(ExportRoundsZero.round0 defaults P c0 c recs))(ExportRoundsZero.expressions(ExportRoundsZero.round0 defaults P c0 c recs)).
Definition lates r:=((ExportRoundsLater.vn r,ExportRoundsLater.dn r),(ExportRoundsLater.vl r,ExportRoundsLater.dl r),(ExportRoundsLater.ve r,ExportRoundsLater.de r)).
Definition live A(Sel:Sel A):ExportRoundsLater.RR->list A*list nat:=
 match Sel in Sel B return ExportRoundsLater.RR->list B*list nat with
 |Names=>fun r=>(ExportRoundsLater.vn r,ExportRoundsLater.dn r)
 |Levels=>fun r=>(ExportRoundsLater.vl r,ExportRoundsLater.dl r)
 |Expressions=>fun r=>(ExportRoundsLater.ve r,ExportRoundsLater.de r)end.
Definition RRok defaults width P W c b r:=exists ps,PendOK defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)ps/\
 lates r=lates(ExportRoundsLater.roundR P W c(ExportRoundsChunkOffsets.recsOf width b)ps)/\
 ExportRoundsLater.bad(ExportRoundsLater.roundR P W c(ExportRoundsChunkOffsets.recsOf width b)ps)=false.
Theorem live_equal A(Sel:Sel A)r s:lates r=lates s->live A Sel r=live A Sel s.
Proof. destruct Sel;unfold lates,live;intro Same;injection Same;intros;congruence. Qed.
Lemma late_select A(Sel:Sel A)G r s:ExportRoundsLaterContext.LateAll G r s->
 ExportRoundsLate.LateOK A G(inject A Sel)(builder A Sel r)(fst(live A Sel s))(snd(live A Sel s)).
Proof. intros[N[L E]];destruct Sel;assumption. Qed.
Theorem good_lates defaults width P bs W A(Sel:Sel A)c b r:WinInv defaults width P bs W->nth_error bs c=Some b->RRok defaults width P W c b r->
 ExportRoundsLate.LateOK A(ExportRoundsChunkOffsets.winCtx width P(ExportRoundsWindow.c0 W)bs)(inject A Sel)
 (builder A Sel(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c(ExportRoundsChunkOffsets.recsOf width b)))
 (fst(live A Sel r))(snd(live A Sel r)).
Proof.
 intros Inv Found[ps[Pending[Same Good]]];rewrite(live_equal A Sel _ _ Same).
 apply late_select.
 eapply (fun proof=>proj1 proof).
 apply ExportRoundsLaterRun.roundR_spec with(defaults:=defaults)(off:=ExportRoundsChunkOffsets.chunkOff width bs c).
 - apply ExportRoundsWindowContext.chunk_context;assumption.
 - apply Pending;exact(proj1(chunk _ _ _ _ _ Inv c b Found)).
 - split;[apply ExportRoundsWindowContext.initial_late;assumption|intros x Impossible;contradiction].
 - exact Good.
Qed.
End ExportRoundsWindowRound.
Print Assumptions ExportRoundsWindowRound.good_lates.
