(** Source finite serial states hold the final tables cut at their counters. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ExportC ExportRoundsCounters.
Import ListNotations ExportRoundsCounters.
Unset Implicit Arguments.
Module ExportRoundsHolds.
Record Holds st T c:Prop:=mkHolds{
 names:forall j,table_get(st_names st)j=if j<?ExportRoundsCounters.names c then tabNames T j else None;
 levels:forall j,table_get(st_levels st)j=if j<?ExportRoundsCounters.levels c then tabLevels T j else None;
 expressions:forall j,table_get(st_exprs st)j=if j<?ExportRoundsCounters.expressions c then tabExpressions T j else None}.
Lemma insert_cut A(tab:list(nat*A))f cut id value:
 (forall j,table_get tab j=if j<?cut then f j else None)->cut<=id->
 (forall j,cut<=j->j<id->f j=None)->f id=Some value->
 forall j,table_get((id,value)::tab)j=if j<?S id then f j else None.
Proof.
 intros Holds Fit Gap Value j;cbn[table_get];destruct(id=?j)eqn:Equal.
 - apply Nat.eqb_eq in Equal;subst j;assert(Bound:(id<?S id)=true)by(apply Nat.ltb_lt;lia);rewrite Bound,Value;reflexivity.
 - apply Nat.eqb_neq in Equal;rewrite Holds;destruct(j<?cut)eqn:Below.
   + apply Nat.ltb_lt in Below;assert(Bound:(j<?S id)=true)by(apply Nat.ltb_lt;lia);rewrite Bound;reflexivity.
   + apply Nat.ltb_ge in Below;destruct(j<?S id)eqn:Inside;[apply Nat.ltb_lt in Inside;rewrite Gap by lia;reflexivity|reflexivity].
Qed.
Lemma bound_false A(tab:list(nat*A))f cut id:
 (forall j,table_get tab j=if j<?cut then f j else None)->cut<=id->table_bound tab id=false.
Proof.
 intros Holds Fit;unfold table_bound;rewrite Holds;assert(Bound:(id<?cut)=false)by(apply Nat.ltb_ge;exact Fit).
 rewrite Bound;reflexivity.
Qed.
Lemma lookup_equal A kind(tab:list(nat*A))f cut j:
 (forall i,table_get tab i=if i<?cut then f i else None)->
 ExportC.lookup kind tab j=lookup A kind f cut j.
Proof. intro Holds;unfold ExportC.lookup,lookup;rewrite Holds;reflexivity. Qed.
Theorem lk_names st T c:Holds st T c->forall j,
 ExportC.name(ExportC.stateLk st)j=ExportC.name(cutLk T c)j.
Proof. intro H;intro j;apply lookup_equal;apply(names st T c H). Qed.
Theorem lk_levels st T c:Holds st T c->forall j,
 ExportC.level(ExportC.stateLk st)j=ExportC.level(cutLk T c)j.
Proof. intro H;intro j;apply lookup_equal;apply(levels st T c H). Qed.
Theorem lk_expressions st T c:Holds st T c->forall j,
 ExportC.expr(ExportC.stateLk st)j=ExportC.expr(cutLk T c)j.
Proof. intro H;intro j;apply lookup_equal;apply(expressions st T c H). Qed.
End ExportRoundsHolds.
Print Assumptions ExportRoundsHolds.insert_cut.
Print Assumptions ExportRoundsHolds.lk_expressions.
