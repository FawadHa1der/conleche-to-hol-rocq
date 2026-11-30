(** Raw and rich reconstruction read the same source identifiers. A successful
    rich value therefore has an exact raw value whose UTF-8 decoding is it. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax Frontend ScanTypes ExportC AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontUtf8State AguaLFrontInductiveUtf8Lookup.
Import ListNotations ScanTypes AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations AguaLFrontUtf8State AguaLFrontInductiveUtf8Lookup.
Unset Implicit Arguments.
Module AguaLFrontInductiveUtf8Reconstruct.
Theorem result_bind_shape{A B C D}(R:A->B->Prop)(S:C->D->Prop)left right(f:A->ExportC.Result C)(g:B->ExportC.Result D):
 ResultShape R left right->(forall x y,R x y->ResultShape S(f x)(g y))->
 ResultShape S(ExportC.bind left f)(ExportC.bind right g).
Proof.
 intros Related Next;destruct left as[e|x],right as[d|y];cbn[ResultShape]in Related;try contradiction;cbn[ExportC.bind ResultShape];[exact Related|apply Next;exact Related].
Qed.
Theorem option_map_forall{A B}(f:A->option B)raw rich:
 Forall2(fun x y=>f x=Some y)raw rich->optionMapM f raw=Some rich.
Proof. intro Related;induction Related;cbn[optionMapM];[reflexivity|rewrite H,IHRelated;reflexivity]. Qed.
Theorem table_lookup_decodes raw rich:Utf8ExprTable raw rich->forall index,
 ResultShape(fun a b=>decodeExpr a=Some b)(ExportC.lookup ExportC.Expressions raw index)(ExportC.lookup ExportC.Expressions rich index).
Proof.
 intro Related;induction Related as[|[i e][j f]raw rich[Same Decode]Rest IH];intro index.
 - reflexivity.
 - cbn[fst snd]in Same,Decode;subst j;unfold ExportC.lookup;cbn[table_get].
   destruct(Nat.eqb i index);[exact Decode|apply IH].
Qed.
Section Related.
Variables left right:ExportC.Lk.
Hypothesis Names:forall i,ExportC.name left i=ExportC.name right i.
Hypothesis Exprs:forall i,ResultShape(fun a b=>decodeExpr a=Some b)(ExportC.expr left i)(ExportC.expr right i).
Theorem constant_decodes record:
 ResultShape(fun a b=>decodeConstant a=Some b)(ExportC.cvOf left record)(ExportC.cvOf right record).
Proof.
 unfold ExportC.cvOf;rewrite Names;destruct(ExportC.name right(cvName record))as[error|name];cbn[ExportC.bind ResultShape];[reflexivity|].
 pose proof(Exprs(cvType record))as Related.
 destruct(ExportC.expr left(cvType record))as[e|a],(ExportC.expr right(cvType record))as[d|b];cbn[ResultShape]in Related;try contradiction;cbn[ExportC.bind ResultShape];[exact Related|].
 rewrite(mapM_equal _ _ Names).
 destruct(ExportC.mapM(ExportC.name right)(cvLevelParams record))as[error|params];cbn[ExportC.bind ResultShape];[reflexivity|].
 unfold decodeConstant;cbn[cv_type cv_name cv_lparams];rewrite Related;reflexivity.
Qed.
Theorem rule_decodes record:
 ResultShape(fun a b=>decodeRule a=Some b)(ExportC.ruleOf left record)(ExportC.ruleOf right record).
Proof.
 unfold ExportC.ruleOf;rewrite Names;destruct(ExportC.name right(ruleCtor record))as[error|name];cbn[ExportC.bind ResultShape];[reflexivity|].
 pose proof(Exprs(ruleRhs record))as Related.
 destruct(ExportC.expr left(ruleRhs record))as[e|a],(ExportC.expr right(ruleRhs record))as[d|b];cbn[ResultShape]in Related;try contradiction;cbn[ExportC.bind ResultShape];[exact Related|].
 unfold decodeRule;cbn[rr_rhs rr_ctor rr_nfields rr_ctorParams rr_fire rr_k rr_eta];rewrite Related;reflexivity.
Qed.
End Related.
End AguaLFrontInductiveUtf8Reconstruct.
Print Assumptions AguaLFrontInductiveUtf8Reconstruct.constant_decodes.
