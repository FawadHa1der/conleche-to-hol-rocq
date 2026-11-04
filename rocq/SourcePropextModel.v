(** Interpret the exact accepted Iff constructor/recursor records. The
    propositional-extensionality witness follows from their model members,
    not from an extra propositional-extensionality axiom. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BasisSyntax SourceAxiomPins SourcePropextValues.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePropextModel.
Module A:=SourceAxiomPins.
Module B:=BasisSyntax.
Module P:=SourcePropextValues.
Section Model.
Context{V:Type} `{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env)(caps:IndCaps)(rules:list RecRule).
Hypothesis find_iff:Env_find env A.iffName=Some(CIInd(toConstantVal A.iffA)caps).
Hypothesis find_intro:Env_find env A.iffIntroName=Some A.iffIntroA.
Hypothesis find_rec:Env_find env A.iffRecName=Some(CIRec(toConstantVal A.iffRecA)4 4 rules).
Hypothesis find_eq:Env_find env eqName=Some B.eqRaw.
Let cv:=em_cval m.
Definition iffValue phi:=interp cv env phi(fun _=>empty)(EConst A.iffName[]).
Definition introValue phi:=interp cv env phi(fun _=>empty)(EConst A.iffIntroName[]).
Definition recValue phi:=interp cv env phi(fun _=>empty)(EConst A.iffRecName[LZero]).
Lemma intro_reading : forall phi rho,
  interp cv env phi rho(cv_type(toConstantVal A.iffIntroA))=P.introType(iffValue phi).
Proof.
  intros phi rho;unfold P.introType,P.arrow,P.iffType,iffValue,A.iffIntroA;
    cbn[toConstantVal cv_type B.prop B.ap2 interp push];reflexivity.
Qed.
Lemma rec_reading : forall phi rho,
  interp cv env phi rho(instL[uParamName][LZero](cv_type(toConstantVal A.iffRecA)))=
    P.recursorType(iffValue phi)(introValue phi).
Proof.
  intros phi rho;unfold P.recursorType,P.minorType,P.arrow,P.iffType,P.introValue,
    iffValue,introValue,A.iffRecA,A.iffRecIntro.
  cbn[toConstantVal cv_type B.prop B.u B.ap2 B.ap4 instL Level_subst Level_subst_go interp push].
  reflexivity.
Qed.
Lemma intro_member : forall phi,introValue phi ∈ˢ P.introType(iffValue phi).
Proof.
  intro phi;rewrite <-(intro_reading phi(fun _=>empty)).
  pose proof(proj2(proj2(@em_type_ok V ST env m A.iffIntroName A.iffIntroA find_intro phi(fun _=>empty)[]eq_refl)))as ht.
  assert(hclosed:instL(cv_lparams(toConstantVal A.iffIntroA))[](cv_type(toConstantVal A.iffIntroA))=
    cv_type(toConstantVal A.iffIntroA))by reflexivity.
  rewrite hclosed in ht;exact ht.
Qed.
Lemma rec_member : forall phi,recValue phi ∈ˢ P.recursorType(iffValue phi)(introValue phi).
Proof.
  intro phi;rewrite <-(rec_reading phi(fun _=>empty)).
  pose proof(proj2(proj2(@em_type_ok V ST env m A.iffRecName(CIRec(toConstantVal A.iffRecA)4 4 rules)
    find_rec phi(fun _=>empty)[LZero]eq_refl)))as ht.
  exact ht.
Qed.
Lemma propext_reading : forall phi rho,
  interp cv env phi rho(cv_type A.propextA)=P.propextType(iffValue phi).
Proof.
  intros phi rho;unfold A.propextA,P.propextType,P.iffType,iffValue.
  cbn[cv_type B.prop B.ap2 B.ap3 interp push].
  apply piV_congr;intros X hX;apply piV_congr;intros Y hY;apply piV_congr;intros h hh.
  rewrite find_eq.
  exact(@em_eq_law V ST env m B.eqRaw(LSucc LZero)phi(typeU 0)X Y
    find_eq(typeU_mem_typeU_succ 0)hX hY).
Qed.
Theorem member : forall phi rho,pt ∈ˢ interp cv env phi rho(cv_type A.propextA).
Proof.
  intros phi rho;rewrite propext_reading.
  exact(P.propext_member(iffValue phi)(introValue phi)(recValue phi)(intro_member phi)(rec_member phi)).
Qed.
End Model.
End SourcePropextModel.
Print Assumptions SourcePropextModel.member.
