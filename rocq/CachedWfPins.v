(** Exact indexed WF-operation variant, certificate and type-pin guards.
    They retain the source order and inspect the same parsed proof blobs. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality BlockInstall BasisSyntax CoreLiteralGuards CoreNative NatOperationChecks NatWfChecks
  SourceIndex CachedGuards CachedNatPins.
Import ListNotations.
Unset Implicit Arguments.
Module CachedWfPins.
Import BlockInstallation CoreLiteralGuards CoreNative NatOperationChecks NatWfChecks.
Definition typeStored fe n:=match SourceIndex.find fe n with Some ci=>cv_type(toConstantVal ci)|None=>ESort LZero end.
Definition certGuard fe c annVal hyps eqE proof:=let proof':=substConstAll c annVal proof in
  looseBVarsBounded 0 proof' &&negb(hasFvar proof') &&allLevelParamsDefined[]proof' &&CachedGuards.constsResolveFP fe proof' &&
  forallb(CachedGuards.constsResolveFP fe)(map(substConst0 c annVal)hyps) &&
  CachedGuards.constsResolveFP fe(substConst0 c annVal eqE).
Definition envGuard fe c:=CachedNatPins.guard fe c &&forallb(CachedNatPins.stored fe)(natOpDeps c) &&
  (match SourceIndex.find fe eqName with Some ci=>ci_eqb ci BasisSyntax.BasisSyntax.eqRaw|None=>false end) &&
  (match SourceIndex.find fe boolTrueName with Some ci=>eqExpr(cv_type(toConstantVal ci))(EConst boolName[])|None=>false end) &&
  (match SourceIndex.find fe boolFalseName with Some ci=>eqExpr(cv_type(toConstantVal ci))(EConst boolName[])|None=>false end).
Definition pinGuard ps fe c:=
  looseBVarsBounded 0(divModDeclPin ps c) &&negb(hasFvar(divModDeclPin ps c)) &&
  allLevelParamsDefined[](divModDeclPin ps c) &&CachedGuards.constsResolveFP fe(divModDeclPin ps c) &&
  forallb(fun p=>isSome(SourceIndex.find fe(fst p)) &&negb(hasFvar(typeStored fe(fst p))) &&
    looseBVarsBounded 0(snd p) &&negb(hasFvar(snd p)) &&CachedGuards.constsResolveFP fe(snd p))(divModTypePins ps c).
Definition certsGuard ps fe c annVal:=
  forallb(fun p=>certGuard fe c annVal(fst(fst p))(snd(fst p))(snd p))
    (combine(divModCertStmts c)(divModCertProofs ps c)).
Lemma all_equal:forall A(f g:A->bool),(forall x,f x=g x)->forall xs,forallb f xs=forallb g xs.
Proof. intros A f g h xs;induction xs;[reflexivity|cbn[forallb];rewrite h,IHxs;reflexivity]. Qed.
Section Correspondence.
Variables(fe:SourceIndex.Indexed)(env:Env).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Theorem type_reference:forall n,typeStored fe n=typePinStored env n.
Proof. intro;unfold typeStored,typePinStored;rewrite lookup;reflexivity. Qed.
Theorem cert_reference:forall c annVal hyps eqE proof,certGuard fe c annVal hyps eqE proof=divModCertGuard env c annVal hyps eqE proof.
Proof.
  intros;unfold certGuard,divModCertGuard;
    rewrite !(CachedGuards.resolution_corresponds fe env lookup).
  rewrite(all_equal Expr(CachedGuards.constsResolveFP fe)(constsResolve env)(CachedGuards.resolution_corresponds fe env lookup));reflexivity.
Qed.
Theorem env_reference:forall c,envGuard fe c=divModEnvGuard env c.
Proof.
  intro;unfold envGuard,divModEnvGuard;rewrite(CachedNatPins.guard_reference fe env lookup),
    (CachedNatPins.dependencies_reference fe env lookup);repeat rewrite lookup;reflexivity.
Qed.
Theorem pin_reference:forall ps c,pinGuard ps fe c=divModPinGuard ps env c.
Proof.
  intros;unfold pinGuard,divModPinGuard;rewrite(CachedGuards.resolution_corresponds fe env lookup).
  f_equal;apply all_equal;intro p;rewrite lookup,type_reference,(CachedGuards.resolution_corresponds fe env lookup);reflexivity.
Qed.
Theorem certs_reference:forall ps c value,certsGuard ps fe c value=divModCertsGuard ps env c value.
Proof. intros;unfold certsGuard,divModCertsGuard;apply all_equal;intro p;apply cert_reference. Qed.
End Correspondence.
End CachedWfPins.
Print Assumptions CachedWfPins.env_reference.
Print Assumptions CachedWfPins.certs_reference.
