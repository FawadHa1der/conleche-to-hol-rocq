(** UTF-8 interpretation preserves every lookup observation made by the
    inductive validator, including missing-index failures. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportC AguaLFrontUtf8Syntax AguaLFrontUtf8State AguaLFrontInductiveUtf8Shape.
Import ListNotations AguaLFrontUtf8Syntax AguaLFrontUtf8State AguaLFrontInductiveUtf8Shape.
Unset Implicit Arguments.
Module AguaLFrontInductiveUtf8Lookup.
Definition ExprShape a b:=ExportC.indPiTeleLen a=ExportC.indPiTeleLen b /\
 ExportC.piSortTeleLen a=ExportC.piSortTeleLen b /\indResultSort a=indResultSort b.
Definition ResultShape{A B}(R:A->B->Prop)(left:ExportC.Result A)(right:ExportC.Result B):Prop:=
 match left,right with inl e,inl f=>e=f|inr x,inr y=>R x y|_,_=>False end.
Theorem table_lookup_shapes raw rich:Utf8ExprTable raw rich->forall index,
 ResultShape ExprShape(ExportC.lookup ExportC.Expressions raw index)(ExportC.lookup ExportC.Expressions rich index).
Proof.
 intro Related;induction Related as[|[i e][j f]raw rich[Same Decode]Rest IH];intro index.
 - reflexivity.
 - cbn[fst snd]in Same,Decode;subst j;unfold ExportC.lookup;cbn[table_get].
   destruct(Nat.eqb i index);[apply decode_inductive_shape;exact Decode|apply IH].
Qed.
Theorem mapM_shapes{A B C}(f:A->ExportC.Result B)(g:A->ExportC.Result C)(R:B->C->Prop):
 (forall x,ResultShape R(f x)(g x))->forall xs,ResultShape(Forall2 R)(ExportC.mapM f xs)(ExportC.mapM g xs).
Proof.
 intros Related xs;induction xs as[|x xs IH];[constructor|].
 cbn[ExportC.mapM];pose proof(Related x)as Head.
 destruct(f x)as[e|v],(g x)as[d|w];cbn[ResultShape]in Head;try contradiction;
 cbn[ExportC.bind ResultShape];[exact Head|].
 destruct(ExportC.mapM f xs)as[e|vs],(ExportC.mapM g xs)as[d|ws];cbn[ResultShape]in IH;try contradiction;
 cbn[ExportC.bind ResultShape];[exact IH|constructor;assumption].
Qed.
Theorem mapM_equal{A B}(f g:A->ExportC.Result B):
 (forall x,f x=g x)->forall xs,ExportC.mapM f xs=ExportC.mapM g xs.
Proof. intros Same xs;induction xs;cbn[ExportC.mapM];[reflexivity|now rewrite Same,IHxs]. Qed.
Theorem state_lookup_shapes raw rich:Utf8State raw rich->
 (forall i,ExportC.name(ExportC.stateLk raw)i=ExportC.name(ExportC.stateLk rich)i)/\
 (forall i,ResultShape ExprShape(ExportC.expr(ExportC.stateLk raw)i)(ExportC.expr(ExportC.stateLk rich)i)).
Proof.
 intro Related;split.
 - intro i;cbn[ExportC.stateLk ExportC.name];now rewrite(utf8_names raw rich Related).
 - intro i;apply table_lookup_shapes;exact(utf8_exprs raw rich Related).
Qed.
End AguaLFrontInductiveUtf8Lookup.
Print Assumptions AguaLFrontInductiveUtf8Lookup.state_lookup_shapes.
