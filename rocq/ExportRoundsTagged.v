(** Source Good.lean's tagged lookups and successful line-value observation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax ScanTypes ExportC ExportRoundsPages ExportRoundsCounters
 ExportRoundsCounterOrder ExportRoundBuilders ExportRoundBuilderRefinement.
Import ListNotations ScanTypes ExportRoundsCounterOrder.
Unset Implicit Arguments.
Module ExportRoundsTagged.
Inductive TV:=NameValue(v:Name)|LevelValue(v:Level)|ExprValue(v:Expr).
Definition tag v:=match v with NameValue _=>N|LevelValue _=>L|ExprValue _=>E end.
Definition tableAt(T:ExportRoundsCounters.Tabs)t j:=match t with
 |N=>option_map NameValue(ExportRoundsCounters.tabNames T j)
 |L=>option_map LevelValue(ExportRoundsCounters.tabLevels T j)
 |E=>option_map ExprValue(ExportRoundsCounters.tabExpressions T j)end.
Definition answer Err A(r:(Err+A)%type):=match r with inl _=>None|inr v=>Some v end.
Definition lkAt Err(Lk:ExportRoundBuilders.Lk Err)t j:=match t with
 |N=>option_map NameValue(answer Err Name(ExportRoundBuilders.name Err Lk j))
 |L=>option_map LevelValue(answer Err Level(ExportRoundBuilders.level Err Lk j))
 |E=>option_map ExprValue(answer Err Expr(ExportRoundBuilders.expr Err Lk j))end.
Definition mapResult Err A B(f:A->B)(r:(Err+A)%type):(Err+B)%type:=match r with inl e=>inl e|inr v=>inr(f v)end.
Definition lineVal Err bad Lk record:=match record with
 |LRName _ x=>Some(mapResult Err Name TV NameValue(ExportRoundBuilders.nameOf Err Lk x))
 |LRLevel _ x=>Some(mapResult Err Level TV LevelValue(ExportRoundBuilders.levelOf Err Lk x))
 |LRExpr _ x=>Some(mapResult Err Expr TV ExprValue(ExportRoundBuilders.exprOf Err bad Lk x))
 |_=>None end.
Definition ExtAt Err Err'(a:ExportRoundBuilders.Lk Err)(b:ExportRoundBuilders.Lk Err'):=
 forall t j v,lkAt Err a t j=Some v->lkAt Err' b t j=Some v.
Lemma table_type T t j v:tableAt T t j=Some v->tag v=t.
Proof.
 destruct t;unfold tableAt;destruct(ExportRoundsCounters.tabNames T j),
  (ExportRoundsCounters.tabLevels T j),(ExportRoundsCounters.tabExpressions T j);cbn[option_map];intro Found;inversion Found;reflexivity.
Qed.
Lemma lookup_type Err Lk t j v:lkAt Err Lk t j=Some v->tag v=t.
Proof.
 destruct t;unfold lkAt;destruct(ExportRoundBuilders.name Err Lk j),
  (ExportRoundBuilders.level Err Lk j),(ExportRoundBuilders.expr Err Lk j);cbn[answer option_map];intro Found;inversion Found;reflexivity.
Qed.
Lemma mapped Err A f(r:(Err+A)%type)v:mapResult Err A TV f r=inr v->exists a,r=inr a/\v=f a.
Proof. destruct r;cbn[mapResult];[discriminate|intro Eq;inversion Eq;eauto]. Qed.
Lemma ext_split Err Err' a b:ExtAt Err Err' a b->
 (forall j,ExportRoundBuilderRefinement.Refines Err Err' Name(ExportRoundBuilders.name Err a j)(ExportRoundBuilders.name Err' b j))/\
 (forall j,ExportRoundBuilderRefinement.Refines Err Err' Level(ExportRoundBuilders.level Err a j)(ExportRoundBuilders.level Err' b j))/\
 (forall j,ExportRoundBuilderRefinement.Refines Err Err' Expr(ExportRoundBuilders.expr Err a j)(ExportRoundBuilders.expr Err' b j)).
Proof.
 intro H;split;[|split];intros j v Found.
 - specialize(H N j(NameValue v));unfold lkAt in H;rewrite Found in H;cbn[answer option_map]in H.
   specialize(H eq_refl);destruct(ExportRoundBuilders.name Err' b j);cbn[answer option_map]in H;inversion H;reflexivity.
 - specialize(H L j(LevelValue v));unfold lkAt in H;rewrite Found in H;cbn[answer option_map]in H.
   specialize(H eq_refl);destruct(ExportRoundBuilders.level Err' b j);cbn[answer option_map]in H;inversion H;reflexivity.
 - specialize(H E j(ExprValue v));unfold lkAt in H;rewrite Found in H;cbn[answer option_map]in H.
   specialize(H eq_refl);destruct(ExportRoundBuilders.expr Err' b j);cbn[answer option_map]in H;inversion H;reflexivity.
Qed.
Theorem line_mono Err Err' bad other a b record v:ExtAt Err Err' a b->
 lineVal Err bad a record=Some(inr v)->lineVal Err' other b record=Some(inr v).
Proof.
 intro Ext;destruct(ext_split Err Err' a b Ext)as[Nm[Lv Ex]].
 destruct record;cbn[lineVal];try discriminate;intro Found;injection Found as Found;
 apply mapped in Found as[x[Found->]].
 - rewrite(ExportRoundBuilderRefinement.name_refines Err Err' a b Nm r x Found);reflexivity.
 - rewrite(ExportRoundBuilderRefinement.level_refines Err Err' a b Nm Lv r x Found);reflexivity.
 - rewrite(ExportRoundBuilderRefinement.expr_refines Err Err' a b Nm Lv Ex bad other r x Found);reflexivity.
Qed.
Theorem line_type Err bad Lk record t j v:idAt t record=Some j->lineVal Err bad Lk record=Some(inr v)->tag v=t.
Proof.
 destruct record,t;cbn[idAt wt ExportRoundsRecordKeys.ExportRoundsRecordKeys.idAt];try discriminate;
 intros Id Found;cbn[lineVal]in Found;injection Found as Found;apply mapped in Found as[x[Found->]];reflexivity.
Qed.
Theorem cut T c t j:lkAt ExportC.Failure(ExportRoundBuilders.fromExport(ExportRoundsCounters.cutLk T c))t j=
 if j<?atTable c t then tableAt T t j else None.
Proof.
 destruct t;unfold lkAt,ExportRoundBuilders.fromExport,ExportRoundsCounters.cutLk,tableAt;
 cbn[ExportRoundBuilders.name ExportRoundBuilders.level ExportRoundBuilders.expr ExportC.name ExportC.level ExportC.expr atTable];
 unfold ExportRoundsCounters.lookup;destruct(j<?ExportRoundsCounters.names c),
  (j<?ExportRoundsCounters.levels c),(j<?ExportRoundsCounters.expressions c);
 destruct(ExportRoundsCounters.tabNames T j),(ExportRoundsCounters.tabLevels T j),(ExportRoundsCounters.tabExpressions T j);reflexivity.
Qed.
End ExportRoundsTagged.
Print Assumptions ExportRoundsTagged.line_mono.
Print Assumptions ExportRoundsTagged.cut.
