(** Nat.div/mod variant probes retain the source's ordered repeated
    type reads, proof/hypothesis resolution and zipped certificates. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax SyntaxEquality BlockInstall CoreLiteralGuards CoreNative NatOperationChecks NatWfChecks
 SourceIndex CachedWfPins SourcePromiseQueryProgram SourcePromiseGuardQueries SourcePromiseReductionQueries
 SourcePromiseNatQueries SourcePromiseAxiomQueries.
Import ListNotations BlockInstallation CoreLiteralGuards CoreNative NatOperationChecks NatWfChecks.
Unset Implicit Arguments.
Module SourcePromiseWfQueries.
Module Q:=SourcePromiseQueryProgram.
Module G:=SourcePromiseGuardQueries.
Module J:=SourcePromiseReductionQueries.
Module N:=SourcePromiseNatQueries.
Module A:=SourcePromiseAxiomQueries.
Module D:=CachedWfPins.
Definition typeStored n:=Q.constant Expr n(fun found=>Q.ret Expr(match found with Some ci=>cv_type(toConstantVal ci)|None=>ESort LZero end)).
Definition certGuard c value hyps eqE proof:=let next:=substConstAll c value proof in
 G.andThen(G.andThen(G.andThen
 (Q.ret bool(looseBVarsBounded 0 next&&negb(hasFvar next)&&allLevelParamsDefined[]next))
 (G.resolution next))(J.all G.resolution(map(substConst0 c value)hyps)))
 (G.resolution(substConst0 c value eqE)).
Definition envGuard c:=G.andThen(G.andThen(G.andThen(G.andThen
 (N.guard c)(J.all N.stored(natOpDeps c)))A.eqPresent)
 (G.test boolTrueName(fun found=>match found with Some ci=>eqExpr(cv_type(toConstantVal ci))(EConst boolName[])|None=>false end)))
 (G.test boolFalseName(fun found=>match found with Some ci=>eqExpr(cv_type(toConstantVal ci))(EConst boolName[])|None=>false end)).
Definition pinOne(p:Name*Expr):=G.andThen(G.andThen(G.andThen(G.andThen
 (G.known(fst p))(Q.bind Expr bool(typeStored(fst p))(fun ty=>Q.ret bool(negb(hasFvar ty)))))
 (Q.ret bool(looseBVarsBounded 0(snd p))))(Q.ret bool(negb(hasFvar(snd p)))))(G.resolution(snd p)).
Definition pinGuard ps c:=G.andThen(G.andThen
 (Q.ret bool(looseBVarsBounded 0(divModDeclPin ps c)&&negb(hasFvar(divModDeclPin ps c))&&allLevelParamsDefined[](divModDeclPin ps c)))
 (G.resolution(divModDeclPin ps c)))(J.all pinOne(divModTypePins ps c)).
Definition certsGuard ps c value:=J.all(fun p=>certGuard c value(fst(fst p))(snd(fst p))(snd p))
 (combine(divModCertStmts c)(divModCertProofs ps c)).
Theorem type_exact fe n:Q.interpret Expr(typeStored n)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.typeStored fe n.
Proof. reflexivity. Qed.
Theorem resolution_all fe es:Q.interpret bool(J.all G.resolution es)(SourceIndex.find fe)(SourceIndex.rawTable fe)=forallb(CachedGuards.CachedGuards.constsResolveFP fe)es.
Proof. rewrite J.all_exact;apply D.all_equal;intro;apply G.resolution_exact. Qed.
Theorem cert_exact fe c value hyps eqE proof:Q.interpret bool(certGuard c value hyps eqE proof)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.certGuard fe c value hyps eqE proof.
Proof. unfold certGuard,D.certGuard;rewrite !G.and_exact,!G.resolution_exact,resolution_all;reflexivity. Qed.
Theorem env_exact fe c:Q.interpret bool(envGuard c)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.envGuard fe c.
Proof. unfold envGuard,D.envGuard;rewrite !G.and_exact,N.guard_exact,N.dependencies_exact,A.eq_exact;reflexivity. Qed.
Theorem pin_one_exact fe p:Q.interpret bool(pinOne p)(SourceIndex.find fe)(SourceIndex.rawTable fe)=
 isSome(SourceIndex.find fe(fst p))&&negb(hasFvar(D.typeStored fe(fst p)))&&looseBVarsBounded 0(snd p)&&negb(hasFvar(snd p))&&CachedGuards.CachedGuards.constsResolveFP fe(snd p).
Proof. unfold pinOne;rewrite !G.and_exact,Q.bind_interpret,type_exact,G.resolution_exact;reflexivity. Qed.
Theorem pin_exact fe ps c:Q.interpret bool(pinGuard ps c)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.pinGuard ps fe c.
Proof.
 unfold pinGuard,D.pinGuard;rewrite !G.and_exact,G.resolution_exact,J.all_exact.
 f_equal;apply D.all_equal;intro;apply pin_one_exact.
Qed.
Theorem certs_exact fe ps c value:Q.interpret bool(certsGuard ps c value)(SourceIndex.find fe)(SourceIndex.rawTable fe)=D.certsGuard ps fe c value.
Proof. unfold certsGuard,D.certsGuard;rewrite J.all_exact;apply D.all_equal;intro;apply cert_exact. Qed.
End SourcePromiseWfQueries.
Print Assumptions SourcePromiseWfQueries.env_exact.
Print Assumptions SourcePromiseWfQueries.pin_exact.
Print Assumptions SourcePromiseWfQueries.certs_exact.
