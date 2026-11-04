(** The exact stored Nonempty introduction and Prop recursor types supply
    the membership needed by the constructed choice value. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory Syntax Denotes Semantics BasisSyntax SourceAxiomPins SourceChoiceValues.
Import ListNotations.
Unset Implicit Arguments.
Module SourceChoiceModel.
Module A:=SourceAxiomPins.
Module B:=BasisSyntax.
Module Q:=SourceChoiceValues.
Section Model.
Context{V:Type} `{ST:SetTheory V}.
Variable(M:Primitive.Meta V).
Variables(env:Env)(m:EnvModel env)(rules:list RecRule).
Hypothesis find_intro:Env_find env A.nonemptyIntroName=Some A.nonemptyIntroA.
Hypothesis find_rec:Env_find env A.nonemptyRecName=Some(CIRec(toConstantVal A.nonemptyRecA)3 3 rules).
Let cv:=em_cval m.
Definition nonemptyValue phi:=interp cv env phi(fun _=>empty)(EConst A.nonemptyName[B.u]).
Definition introValue phi:=interp cv env phi(fun _=>empty)(EConst A.nonemptyIntroName[B.u]).
Definition recValue phi:=interp cv env phi(fun _=>empty)(EConst A.nonemptyRecName[B.u]).
Definition value phi:=Q.choiceValue M(nonemptyValue phi)(phi uParamName).
Lemma intro_reading : forall phi rho,
  interp cv env phi rho(instL[uParamName][B.u](cv_type(toConstantVal A.nonemptyIntroA)))=
    Q.introType(nonemptyValue phi)(phi uParamName).
Proof.
  intros phi rho;unfold Q.introType,nonemptyValue,A.nonemptyIntroA.
  cbn[toConstantVal cv_type B.prop B.u instL Level_subst Level_subst_go interp push];reflexivity.
Qed.
Lemma rec_reading : forall phi rho,
  interp cv env phi rho(instL[uParamName][B.u](cv_type(toConstantVal A.nonemptyRecA)))=
    Q.recursorType(nonemptyValue phi)(introValue phi)(phi uParamName).
Proof.
  intros phi rho;unfold Q.recursorType,Q.minorType,nonemptyValue,introValue,A.nonemptyRecA.
  cbn[toConstantVal cv_type B.prop B.u B.ap2 instL Level_subst Level_subst_go interp push];reflexivity.
Qed.
Lemma intro_member : forall phi,introValue phi ∈ˢ Q.introType(nonemptyValue phi)(phi uParamName).
Proof.
  intro phi;rewrite <-(intro_reading phi(fun _=>empty)).
  exact(proj2(proj2(@em_type_ok V ST env m A.nonemptyIntroName A.nonemptyIntroA find_intro phi(fun _=>empty)[B.u]eq_refl))).
Qed.
Lemma rec_member : forall phi,recValue phi ∈ˢ Q.recursorType(nonemptyValue phi)(introValue phi)(phi uParamName).
Proof.
  intro phi;rewrite <-(rec_reading phi(fun _=>empty)).
  exact(proj2(proj2(@em_type_ok V ST env m A.nonemptyRecName(CIRec(toConstantVal A.nonemptyRecA)3 3 rules)
    find_rec phi(fun _=>empty)[B.u]eq_refl))).
Qed.
Lemma choice_reading : forall phi rho,
  interp cv env phi rho(cv_type A.choiceA)=Q.choiceType(nonemptyValue phi)(phi uParamName).
Proof.
  intros phi rho;unfold A.choiceA,Q.choiceType,nonemptyValue;cbn[cv_type B.u interp push];reflexivity.
Qed.
Theorem member : forall phi rho,value phi ∈ˢ interp cv env phi rho(cv_type A.choiceA).
Proof.
  intros phi rho;rewrite choice_reading.
  exact(Q.choice_member M(nonemptyValue phi)(introValue phi)(recValue phi)(phi uParamName)
    (intro_member phi)(rec_member phi)).
Qed.
Theorem congr : forall phi psi,(forall n,phi n=psi n)->value phi=value psi.
Proof.
  intros phi psi he;unfold value.
  assert(hne:nonemptyValue phi=nonemptyValue psi).
  { unfold nonemptyValue;apply interp_phi_congr;[exact(@em_cval_congr V ST env m)|exact he]. }
  rewrite hne,(he uParamName);reflexivity.
Qed.
End Model.
End SourceChoiceModel.
Print Assumptions SourceChoiceModel.member.
