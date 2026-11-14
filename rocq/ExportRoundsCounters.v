(** The source rounds parser's counters, order guard and cut lookups. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportRoundsCounters.
Record Ctr:=mkCtr{names:nat;levels:nat;expressions:nat}.
Definition initial:=mkCtr 1 1 0.
Definition step c record:=match record with
 |LRName i _=>mkCtr(S i)(levels c)(expressions c)
 |LRLevel i _=>mkCtr(names c)(S i)(expressions c)
 |LRExpr i _=>mkCtr(names c)(levels c)(S i)|_=>c end.
Fixpoint stepAll c records:=match records with[]=>c|r::rs=>stepAll(step c r)rs end.
Definition fits c record:=match record with
 |LRName i _=>names c<=?i|LRLevel i _=>levels c<=?i|LRExpr i _=>expressions c<=?i|_=>true end.
Definition beq a b:=(names a=?names b)&&(levels a=?levels b)&&(expressions a=?expressions b).
Definition Le a b:=names a<=names b/\levels a<=levels b/\expressions a<=expressions b.
Theorem beq_iff a b:beq a b=true<->a=b.
Proof.
 destruct a as[an al ae],b as[bn bl be];unfold beq;cbn[names levels expressions];rewrite !Bool.andb_true_iff,!Nat.eqb_eq.
 split;[intros[[-> ->]->];reflexivity|intro E;inversion E;auto].
Qed.
Theorem step_monotone c record:fits c record=true->Le c(step c record).
Proof. destruct record;unfold fits,Le,step;cbn[names levels expressions];intro Fit;try apply Nat.leb_le in Fit;intuition lia. Qed.
Fixpoint Increasing c records:Prop:=match records with[]=>True|r::rs=>fits c r=true/\Increasing(step c r)rs end.
Theorem monotone records:forall c,Increasing c records->Le c(stepAll c records).
Proof.
 induction records as[|r rs IH];intros c Order;[unfold Le;auto|].
 destruct Order as[Fit Tail];pose proof(step_monotone c r Fit)as Step;pose proof(IH(step c r)Tail)as Rest.
 cbn[stepAll];unfold Le in *;intuition lia.
Qed.
Record Tabs:=mkTabs{tabNames:nat->option Name;tabLevels:nat->option Level;tabExpressions:nat->option Expr}.
Definition lookup A kind(table:nat->option A)cut index:ExportC.Result A:=
 match(if index<?cut then table index else None)with
 |Some value=>inr value|None=>inl(ExportC.ParseFailure(ExportC.Undefined kind index))end.
Definition cutLk tabs c:=ExportC.mkLk(lookup _ ExportC.Names(tabNames tabs)(names c))
 (lookup _ ExportC.Levels(tabLevels tabs)(levels c))(lookup _ ExportC.Expressions(tabExpressions tabs)(expressions c)).
Definition stateTabs st:=mkTabs(table_get(st_names st))(table_get(st_levels st))(table_get(st_exprs st)).
Definition Bounded A(table:list(nat*A))cut:=Forall(fun item=>fst item<cut)table.
Definition StateBound st c:=Bounded _ (st_names st)(names c)/\Bounded _ (st_levels st)(levels c)/\Bounded _ (st_exprs st)(expressions c).
Theorem initial_bounded:StateBound StateD_init initial.
Proof. repeat split;repeat constructor;cbn;lia. Qed.
Lemma outside A table cut index:Bounded A table cut->cut<=index->table_get table index=None.
Proof.
 intros Bound Range;induction Bound as[|[key value]table Head Tail IH];[reflexivity|].
 cbn[table_get fst]in *;assert(Different:(key=?index)=false)by(apply Nat.eqb_neq;lia);rewrite Different;exact IH.
Qed.
Theorem cut_lookup A kind table cut index:Bounded A table cut->
 lookup A kind(table_get table)cut index=ExportC.lookup kind table index.
Proof.
 intro Bound;unfold lookup,ExportC.lookup;destruct(index<?cut)eqn:Inside;[reflexivity|].
 apply Nat.ltb_ge in Inside;rewrite(outside A table cut index Bound Inside);reflexivity.
Qed.
Theorem cut_agrees st c:StateBound st c->
 (forall i,ExportC.name(cutLk(stateTabs st)c)i=ExportC.name(ExportC.stateLk st)i)/\
 (forall i,ExportC.level(cutLk(stateTabs st)c)i=ExportC.level(ExportC.stateLk st)i)/\
 (forall i,ExportC.expr(cutLk(stateTabs st)c)i=ExportC.expr(ExportC.stateLk st)i).
Proof. intros[N[L E]];split;[intro;apply cut_lookup;exact N|split;intro;apply cut_lookup;assumption]. Qed.
End ExportRoundsCounters.
Print Assumptions ExportRoundsCounters.cut_agrees.
