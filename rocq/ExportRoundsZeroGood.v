(** Every actual first-round builder success is a Good entry in every
    containing window, using only the previously computed chunk entries. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood
 ExportRoundsEmbedding ExportRoundsSelector ExportRoundsRecordKeys ExportRoundsBuilder ExportRoundBuilders
 ExportRoundsZero ExportRoundsZeroLookup ExportRoundsZeroInvariant ExportRoundsZeroReferences ExportRoundsZeroEntries.
Import ListNotations ScanTypes ExportRoundsCounterOrder ExportRoundsTagged ExportRoundsGood ExportRoundsEmbedding.
Unset Implicit Arguments.
Module ExportRoundsZeroGood.
Definition EntriesAll P c0 recs s prefix:=
 ExportRoundsZeroReferences.Entries Name ExportRoundsSelector.Names P c0 recs(ExportRoundsZero.names s)
  (ExportRoundsRecordKeys.idsT ExportRoundsZeroLookup.NameTable prefix)/\
 ExportRoundsZeroReferences.Entries Level ExportRoundsSelector.Levels P c0 recs(ExportRoundsZero.levels s)
  (ExportRoundsRecordKeys.idsT ExportRoundsZeroLookup.LevelTable prefix)/\
 ExportRoundsZeroReferences.Entries Expr ExportRoundsSelector.Expressions P c0 recs(ExportRoundsZero.expressions s)
  (ExportRoundsRecordKeys.idsT ExportRoundsZeroLookup.ExprTable prefix).
Theorem initial P c0 recs:EntriesAll P c0 recs ExportRoundsZero.initial[].
Proof. split;[apply ExportRoundsZeroEntries.blank|split;apply ExportRoundsZeroEntries.blank]. Qed.
Lemma lookup_all Err Lk(Q:Tb->nat->TV->Prop):
 (forall j v,ExportRoundBuilders.name Err Lk j=inr v->Q N j(NameValue v))->
 (forall j v,ExportRoundBuilders.level Err Lk j=inr v->Q L j(LevelValue v))->
 (forall j v,ExportRoundBuilders.expr Err Lk j=inr v->Q E j(ExprValue v))->
 forall t j v,lkAt Err Lk t j=Some v->Q t j v.
Proof.
 intros Names Levels Exprs[]j v Found;unfold lkAt in Found.
 - destruct(ExportRoundBuilders.name Err Lk j)eqn:Value;cbn[answer option_map]in Found;inversion Found;subst;apply Names;exact Value.
 - destruct(ExportRoundBuilders.level Err Lk j)eqn:Value;cbn[answer option_map]in Found;inversion Found;subst;apply Levels;exact Value.
 - destruct(ExportRoundBuilders.expr Err Lk j)eqn:Value;cbn[answer option_map]in Found;inversion Found;subst;apply Exprs;exact Value.
Qed.
Theorem refs defaults P c0 recs p c s:
 ExportRoundsZeroInvariant.TablesInv s(firstn p recs)->EntriesAll P c0 recs s(firstn p recs)->p<=length recs->
 forall G off,Emb G P c0 off recs->forall t j v,
 lkAt ExportRoundsZeroLookup.Miss(ExportRoundsZero.lk defaults P c0 c s)t j=Some v->
 Good G j v/\Allowed G(off+p)t j.
Proof.
 intros[NI[LI EI]][NG[LG EG]]Bound G off Embed;apply lookup_all;intros j v Run.
 - exact(ExportRoundsZeroReferences.refs Name(ExportRoundsZero.defaultName defaults)ExportRoundsSelector.Names P c0 recs p c
    (ExportRoundsZero.names s)NI NG Bound G off Embed j v Run).
 - exact(ExportRoundsZeroReferences.refs Level(ExportRoundsZero.defaultLevel defaults)ExportRoundsSelector.Levels P c0 recs p c
    (ExportRoundsZero.levels s)LI LG Bound G off Embed j v Run).
 - exact(ExportRoundsZeroReferences.refs Expr(ExportRoundsZero.defaultExpr defaults)ExportRoundsSelector.Expressions P c0 recs p c
    (ExportRoundsZero.expressions s)EI EG Bound G off Embed j v Run).
Qed.
Theorem entry defaults P c0 recs p c s r t j v:
 ExportRoundsZeroInvariant.TablesInv s(firstn p recs)->EntriesAll P c0 recs s(firstn p recs)->
 nth_error recs p=Some r->idAt t r=Some j->
 lineVal ExportRoundsZeroLookup.Miss ExportRoundsZeroLookup.Fail(ExportRoundsZero.lk defaults P c0 c s)r=Some(inr v)->
 GoodIn P c0 recs j v.
Proof.
 intros Inv Entries Found Id Built G off Embed.
 assert(Bound:p<=length recs)by(assert(p<length recs)by(apply nth_error_Some;rewrite Found;discriminate);lia).
 pose proof(refs defaults P c0 recs p c s Inv Entries Bound G off Embed)as Refs.
 apply GoodLine with(Err:=ExportRoundsZeroLookup.Miss)(bad:=ExportRoundsZeroLookup.Fail)
  (p:=off+p)(r:=r)(t:=t)(Lk:=ExportRoundsZero.lk defaults P c0 c s).
 - destruct Embed as[_[_[_ Records]]];apply Records;exact Found.
 - exact Id.
 - intros t' i w H;exact(proj1(Refs t' i w H)).
 - intros t' i w H;exact(proj2(Refs t' i w H)).
 - exact Built.
Qed.
End ExportRoundsZeroGood.
Print Assumptions ExportRoundsZeroGood.entry.
