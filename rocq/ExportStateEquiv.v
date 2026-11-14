(** Source StateD.Equiv: table representations may differ while every lookup
    and the ordered declarations agree. No functional extensionality is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC ExportLookupCongruence.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportStateEquiv.
Record Equiv(a b:StateD):Prop:=mkEquiv{
 names:forall j,table_get(st_names a)j=table_get(st_names b)j;
 levels:forall j,table_get(st_levels a)j=table_get(st_levels b)j;
 expressions:forall j,table_get(st_exprs a)j=table_get(st_exprs b)j;
 declarations:st_decls a=st_decls b}.
Definition Rel E A B(R:A->B->Prop)(a:E+A)(b:E+B):Prop:=match a,b with
 |inl e,inl f=>e=f|inr x,inr y=>R x y|_,_=>False end.
Lemma lookup A kind(a b:list(nat*A)):(forall j,table_get a j=table_get b j)->forall j,ExportC.lookup kind a j=ExportC.lookup kind b j.
Proof. intros Same j;unfold ExportC.lookup;rewrite Same;reflexivity. Qed.
Lemma fresh A kind(a b:list(nat*A)):(forall j,table_get a j=table_get b j)->forall j,ExportC.fresh kind a j=ExportC.fresh kind b j.
Proof. intros Same j;unfold ExportC.fresh,table_bound;rewrite Same;reflexivity. Qed.
Lemma insert A(a b:list(nat*A))i v:(forall j,table_get a j=table_get b j)->forall j,table_get((i,v)::a)j=table_get((i,v)::b)j.
Proof. intros Same j;cbn[table_get];rewrite Same;reflexivity. Qed.
Theorem line a b r:Equiv a b->Rel ExportC.Failure StateD StateD Equiv(ExportC.applyLine a r)(ExportC.applyLine b r).
Proof.
 intros[N L E D].
 assert(LN:forall j,ExportC.name(ExportC.stateLk a)j=ExportC.name(ExportC.stateLk b)j)by(apply lookup;exact N).
 assert(LL:forall j,ExportC.level(ExportC.stateLk a)j=ExportC.level(ExportC.stateLk b)j)by(apply lookup;exact L).
 assert(LE:forall j,ExportC.expr(ExportC.stateLk a)j=ExportC.expr(ExportC.stateLk b)j)by(apply lookup;exact E).
 destruct r;cbn[ExportC.applyLine].
 - rewrite(ExportLookupCongruence.names _ _ LN r),(fresh Name ExportC.Names _ _ N i).
   destruct(ExportC.nameOf(ExportC.stateLk b)r);cbn[ExportC.bind Rel];[reflexivity|].
   destruct(ExportC.fresh ExportC.Names(st_names b)i);cbn[ExportC.bind Rel];[reflexivity|].
   constructor;cbn[st_names st_levels st_exprs st_decls];[apply insert;exact N|exact L|exact E|exact D].
 - rewrite(fresh Level ExportC.Levels _ _ L i),(ExportLookupCongruence.levels _ _ LN LL r).
   destruct(ExportC.fresh ExportC.Levels(st_levels b)i);cbn[ExportC.bind Rel];[reflexivity|].
   destruct(ExportC.levelOf(ExportC.stateLk b)r);cbn[ExportC.bind Rel];[reflexivity|].
   constructor;cbn[st_names st_levels st_exprs st_decls];[exact N|apply insert;exact L|exact E|exact D].
 - rewrite(fresh Expr ExportC.Expressions _ _ E i),(ExportLookupCongruence.expressions _ _ LN LL LE r).
   destruct(ExportC.fresh ExportC.Expressions(st_exprs b)i);cbn[ExportC.bind Rel];[reflexivity|].
   destruct(ExportC.exprOf(ExportC.stateLk b)r);cbn[ExportC.bind Rel];[reflexivity|].
   constructor;cbn[st_names st_levels st_exprs st_decls];[exact N|exact L|apply insert;exact E|exact D].
 - rewrite(ExportLookupCongruence.declaration _ _ LN LE d).
   destruct(ExportC.declOf(ExportC.stateLk b)d);cbn[ExportC.bind Rel];[reflexivity|].
   constructor;cbn[st_names st_levels st_exprs st_decls];[exact N|exact L|exact E|rewrite D;reflexivity].
 - constructor;assumption.
 - constructor;assumption.
Qed.
End ExportStateEquiv.
Print Assumptions ExportStateEquiv.line.
