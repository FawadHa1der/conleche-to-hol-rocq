(** Complete structural first-round invariants, including first keys and unique late numbers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax ScanTypes ExportRoundsBuilder ExportRoundsZeroLookup
 ExportRoundBuilders ExportRoundsZero ExportRoundsRecordKeys ExportRoundsBuilderShape.
Import ListNotations ScanTypes ExportRoundsBuilder ExportRoundsZeroLookup ExportRoundsZero ExportRoundsRecordKeys.
Unset Implicit Arguments.
Module ExportRoundsZeroShape.
Definition Strong A t values:=Inv A t values/\ExportRoundsBuilderShape.Head A t values/\ExportRoundsBuilderShape.Unique A t.
Lemma blank_strong A:Strong A(blank A)[].
Proof. split;[apply blank_inv|split;[apply ExportRoundsBuilderShape.blank_head|apply ExportRoundsBuilderShape.blank_unique]]. Qed.
Lemma push_strong A t values id value waiting:Strong A t values->Fits A t id->Strong A(push A t id value waiting)(values++[id]).
Proof.
 intros[I[Head Unique]]Fit;split;[apply push_inv;assumption|split].
 - apply ExportRoundsBuilderShape.push_head;assumption.
 - apply ExportRoundsBuilderShape.push_unique with(values:=values);assumption.
Qed.
Definition TablesInv s records:=Strong Name(names s)(idsT NameTable records)/\
 Strong Level(levels s)(idsT LevelTable records)/\Strong Expr(expressions s)(idsT ExprTable records).
Lemma initial_inv:TablesInv initial[].
Proof. split;[apply blank_strong|split;apply blank_strong]. Qed.
Ltac tables:=unfold TablesInv;cbn[names levels expressions finish];
 repeat first[assumption|eapply push_strong;eassumption|split].
Theorem step_inv defaults P c0 c p record s prefix:TablesInv s prefix->
 bad(step defaults P c0 c p record s)=false->TablesInv(step defaults P c0 c p record s)(prefix++[record]).
Proof.
 intros[N[L E]];unfold TablesInv;rewrite !append;destruct record;
 cbn[idsT idAt step];rewrite ?app_nil_r.
 - destruct(outOfOrder Name(names s)i)eqn:Order;[discriminate|];apply order_guard in Order.
   destruct(ExportRoundBuilders.nameOf Miss(lk defaults P c0 c s)r)as[miss|value];
    [destruct miss|];cbn[bad];try discriminate;intro;tables.
 - destruct(outOfOrder Level(levels s)i)eqn:Order;[discriminate|];apply order_guard in Order.
   destruct(ExportRoundBuilders.levelOf Miss(lk defaults P c0 c s)r)as[miss|value];
    [destruct miss|];cbn[bad];try discriminate;intro;tables.
 - destruct(outOfOrder Expr(expressions s)i)eqn:Order;[discriminate|];apply order_guard in Order.
   destruct(ExportRoundBuilders.exprOf Miss Fail(lk defaults P c0 c s)r)as[miss|value];
    [destruct miss|];cbn[bad];try discriminate;intro;tables.
 - intro;tables.
 - intro;tables.
 - intro;tables.
Qed.
Theorem run_inv records:forall defaults P c0 c p s prefix,TablesInv s prefix->
 bad(runList defaults P c0 c p records s)=false->
 TablesInv(runList defaults P c0 c p records s)(prefix++records).
Proof.
 induction records as[|r rs IH];intros defaults P c0 c p s prefix Inv Good.
 - cbn[runList];rewrite app_nil_r;exact Inv.
 - cbn[runList]in *;destruct(bad(step defaults P c0 c p r s))eqn:Step.
   + rewrite Step in Good;discriminate.
   + replace(prefix++r::rs)with((prefix++[r])++rs)by(rewrite<-app_assoc;reflexivity).
     apply IH;[apply step_inv;assumption|exact Good].
Qed.
Theorem round0_inv defaults P c0 c records:bad(round0 defaults P c0 c records)=false->
 TablesInv(round0 defaults P c0 c records)records.
Proof.
 unfold round0,go;cbn[skipn];intro Good.
 exact(run_inv records defaults P c0 c 0 initial[]initial_inv Good).
Qed.
End ExportRoundsZeroShape.
Print Assumptions ExportRoundsZeroShape.round0_inv.
