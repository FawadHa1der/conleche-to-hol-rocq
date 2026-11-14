(** Every successful actual later-round entry builder is source Good. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportRoundBuilders ExportRoundsCounterOrder ExportRoundsTagged
 ExportRoundsGood ExportRoundsEmbedding ExportRoundsSelector ExportRoundsRecordKeys ExportRoundsZeroLookup
 ExportRoundsZero ExportRoundsZeroInvariant ExportRoundsZeroGood ExportRoundsZeroGoodRun ExportRoundsWindow
 ExportRoundsLater ExportRoundsLaterContext ExportRoundsLaterReferences.
Import ListNotations ScanTypes ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood ExportRoundsEmbedding ExportRoundsLaterContext.
Unset Implicit Arguments.
Module ExportRoundsLaterGood.
Theorem refs defaults G P W c recs off s e p:
 ChunkCtx defaults G P W c recs off->
 LateAll G(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs)s->p<=length recs->
 ExportRoundsZero.kn e=length(ExportRoundsRecordKeys.idsT ExportRoundsZeroLookup.NameTable(firstn p recs))->
 ExportRoundsZero.kl e=length(ExportRoundsRecordKeys.idsT ExportRoundsZeroLookup.LevelTable(firstn p recs))->
 ExportRoundsZero.ke e=length(ExportRoundsRecordKeys.idsT ExportRoundsZeroLookup.ExprTable(firstn p recs))->
 forall t j v,lkAt ExportRoundsZeroLookup.Miss(ExportRoundsLater.lk P W(ExportRoundsWindow.geo W c)s e)t j=Some v->
 Good G j v/\Allowed G(off+p)t j.
Proof.
 intros[Embed Bad Geo Earlier][NL[LL EL]]Bound KN KL KE.
 pose proof(ExportRoundsZeroInvariant.round0_inv defaults P(ExportRoundsWindow.c0 W)c recs Bad)as[NI[LI EI]].
 pose proof(ExportRoundsZeroGoodRun.computed_entries defaults P(ExportRoundsWindow.c0 W)c recs Bad)as[NG[LG EG]].
 rewrite Geo;unfold ExportRoundsLater.lk;rewrite KN,KL,KE.
 apply ExportRoundsZeroGood.lookup_all;intros j v Run.
 - eapply(ExportRoundsLaterReferences.refs Name ExportRoundsSelector.Names P(ExportRoundsWindow.c0 W)recs
    (ExportRoundsZero.names(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
    (ExportRoundsWindow.names W)c G off p(atTable(ctr G off)N)(ExportRoundsLater.vn s)(ExportRoundsLater.dn s));
    [exact NI|exact NG|exact Embed|reflexivity|exact Bound|exact NL|exact(Earlier Name ExportRoundsSelector.Names)|exact Run].
 - eapply(ExportRoundsLaterReferences.refs Level ExportRoundsSelector.Levels P(ExportRoundsWindow.c0 W)recs
    (ExportRoundsZero.levels(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
    (ExportRoundsWindow.levels W)c G off p(atTable(ctr G off)L)(ExportRoundsLater.vl s)(ExportRoundsLater.dl s));
    [exact LI|exact LG|exact Embed|reflexivity|exact Bound|exact LL|exact(Earlier Level ExportRoundsSelector.Levels)|exact Run].
 - eapply(ExportRoundsLaterReferences.refs Expr ExportRoundsSelector.Expressions P(ExportRoundsWindow.c0 W)recs
    (ExportRoundsZero.expressions(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs))
    (ExportRoundsWindow.expressions W)c G off p(atTable(ctr G off)E)(ExportRoundsLater.ve s)(ExportRoundsLater.de s));
    [exact EI|exact EG|exact Embed|reflexivity|exact Bound|exact EL|exact(Earlier Expr ExportRoundsSelector.Expressions)|exact Run].
Qed.
Theorem entry defaults G P W c recs off s e r t j v:
 ChunkCtx defaults G P W c recs off->
 LateAll G(ExportRoundsZero.round0 defaults P(ExportRoundsWindow.c0 W)c recs)s->
 ExportRoundsZero.kn e=length(ExportRoundsRecordKeys.idsT ExportRoundsZeroLookup.NameTable(firstn(ExportRoundsZero.pos e)recs))->
 ExportRoundsZero.kl e=length(ExportRoundsRecordKeys.idsT ExportRoundsZeroLookup.LevelTable(firstn(ExportRoundsZero.pos e)recs))->
 ExportRoundsZero.ke e=length(ExportRoundsRecordKeys.idsT ExportRoundsZeroLookup.ExprTable(firstn(ExportRoundsZero.pos e)recs))->
 nth_error recs(ExportRoundsZero.pos e)=Some r->idAt t r=Some j->
 lineVal ExportRoundsZeroLookup.Miss ExportRoundsZeroLookup.Fail(ExportRoundsLater.lk P W(ExportRoundsWindow.geo W c)s e)r=Some(inr v)->Good G j v.
Proof.
 intros Context Late KN KL KE Found Id Built.
 assert(Bound:ExportRoundsZero.pos e<=length recs)by(assert(ExportRoundsZero.pos e<length recs)by(apply nth_error_Some;rewrite Found;discriminate);lia).
 pose proof(refs defaults G P W c recs off s e(ExportRoundsZero.pos e)Context Late Bound KN KL KE)as Refs.
 apply GoodLine with(Err:=ExportRoundsZeroLookup.Miss)(bad:=ExportRoundsZeroLookup.Fail)
  (p:=off+ExportRoundsZero.pos e)(r:=r)(t:=t)(Lk:=ExportRoundsLater.lk P W(ExportRoundsWindow.geo W c)s e).
 - destruct Context as[[_[_[_ Records]]]Bad Geo Other];apply Records;exact Found.
 - exact Id.
 - intros t' i w H;exact(proj1(Refs t' i w H)).
 - intros t' i w H;exact(proj2(Refs t' i w H)).
 - exact Built.
Qed.
End ExportRoundsLaterGood.
Print Assumptions ExportRoundsLaterGood.entry.
