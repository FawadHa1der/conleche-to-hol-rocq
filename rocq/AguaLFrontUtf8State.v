(** A structural interpretation of the concrete frontend intermediate.
    Source IDs and names/universes are preserved exactly; string literal
    bytes are decoded everywhere in expression and declaration trees. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax Frontend AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations.
Import ListNotations AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations.
Unset Implicit Arguments.
Module AguaLFrontUtf8State.
Definition Utf8ExprTable(raw rich:list(nat*Expr)):=Forall2(fun x y=>fst x=fst y /\decodeExpr(snd x)=Some(snd y))raw rich.
Record Utf8State(raw rich:StateD):Prop:={
 utf8_names:st_names raw=st_names rich;
 utf8_levels:st_levels raw=st_levels rich;
 utf8_exprs:Utf8ExprTable(st_exprs raw)(st_exprs rich);
 utf8_decls:Forall2(fun x y=>decodeDeclaration x=Some y)(st_decls raw)(st_decls rich)
}.
Theorem utf8_table_bound raw rich:Utf8ExprTable raw rich->forall i,table_bound raw i=table_bound rich i.
Proof.
 intro Related;induction Related as[|[i e][j f]raw rich[Same Value]Rest IH];intro k;[reflexivity|].
 cbn[fst snd]in Same;subst j;unfold table_bound;cbn[table_get];destruct(Nat.eqb i k);[reflexivity|exact(IH k)].
Qed.
Theorem utf8_table_get raw rich:Utf8ExprTable raw rich->forall i e,table_get raw i=Some e->
 exists f,table_get rich i=Some f /\decodeExpr e=Some f.
Proof.
 intro Related;induction Related as[|[i e][j f]raw rich[Same Value]Rest IH];intros k value Read;[discriminate|].
 cbn[fst snd]in Same,Value;subst j;cbn[table_get]in Read|-*.
 destruct(Nat.eqb i k);[injection Read as Equal;subst value;exists f;auto|apply IH;exact Read].
Qed.
Lemma utf8_table_cons raw rich i e f:Utf8ExprTable raw rich->decodeExpr e=Some f->Utf8ExprTable((i,e)::raw)((i,f)::rich).
Proof. intros Related Decoded;constructor;[split;[reflexivity|exact Decoded]|exact Related]. Qed.
Theorem utf8_state_init:Utf8State StateD_init StateD_init.
Proof. constructor;cbn[StateD_init st_names st_levels st_exprs st_decls];try reflexivity;constructor. Qed.
End AguaLFrontUtf8State.
Print Assumptions AguaLFrontUtf8State.utf8_table_get.
