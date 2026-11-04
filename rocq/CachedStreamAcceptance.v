(** The actual two-phase cached driver, from empty, refines a successful
    finite pure source fold and constructs its foundation model. General
    inductives remain the explicit declaration-scope restriction. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend BlockInstall CoreReduction CoreKnot
  SourceIndex SourceCheckDecl SourcePartialInvariant SourceReduceInvariant SourceDeclarationAcceptance
  SourceEnvironmentPrefix CachedState CachedInstallDriver CachedImmediate CachedInstallGeometry CachedTwoPhaseReplay.
Import ListNotations.
Unset Implicit Arguments.
Module CachedStreamAcceptance.
Import BlockInstallation SourceEnvironmentPrefix.
Module D:=CachedInstallDriver.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet)(installBlock:CachedImmediate.BlockInstaller).
Hypothesis verified:verifiedChecks mode=true.
Theorem accepted:forall ds env,Forall SourceDeclarationAcceptance.Supported ds->
  CachedImmediate.declarations mode pins installBlock ds=inr env->exists fuel,
    SourceCheckDecl.checkDeclsPure mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins ds=ret env/\
    exists model:EnvModel env,SourcePartialInvariant.Holds C M H env model/\SourceReduceInvariant.Certified env model.
Proof.
  intros ds env hd hr;unfold CachedImmediate.declarations,D.checkDecls in hr.
  destruct(D.install(CachedImmediate.step mode CoreKnot.checkFuel pins installBlock)ds D.initial)as[e|p]eqn:hi;[discriminate|].
  destruct(CachedPending.CachedPending.walk mode(D.environment p)(D.pendingChecks p))as[e|[]]eqn:hc;[discriminate|].
  inversion hr;subst env.
  destruct(CachedInstallGeometry.install ds mode CoreKnot.checkFuel pins installBlock 0 Env_empty[]p hd hi)as[env[hf[he hu]]].
  rewrite hf,CachedTwoPhaseReplay.index_environment.
  rewrite hf in hc;assert(hunique:Unique env)by(apply hu;constructor).
  exact(CachedTwoPhaseReplay.replay C M H mode pins installBlock verified ds 0 Env_empty[]p env(@EnvModel_empty V ST)
    (SourcePartialInvariant.empty C M H)SourceReduceInvariant.empty hd hi hf hunique hc).
Qed.
Theorem no_false:forall ds env,Forall SourceDeclarationAcceptance.Supported ds->
  CachedImmediate.declarations mode pins installBlock ds=inr env->forall cv value,
  cv_type cv=EConst falseName[]->~In(DeclThm cv value)ds.
Proof.
  intros ds env hd hr cv value ht hin;destruct(accepted ds env hd hr)as[f[hf model]].
  exact(SourceDeclarationAcceptance.fold_no_false C M H f mode pins verified ds Env_empty(@EnvModel_empty V ST)env
    (SourcePartialInvariant.empty C M H)SourceReduceInvariant.empty hd hf cv value ht hin).
Qed.
Theorem rejected:forall ds cv value,Forall SourceDeclarationAcceptance.Supported ds->
  In(DeclThm cv value)ds->cv_type cv=EConst falseName[]->exists error,
    CachedImmediate.declarations mode pins installBlock ds=inl error.
Proof.
  intros ds cv value hd hin ht;destruct(CachedImmediate.declarations mode pins installBlock ds)as[e|env]eqn:hr;
    [exists e;reflexivity|exfalso;exact(no_false ds env hd hr cv value ht hin)].
Qed.
End Foundation.
End CachedStreamAcceptance.
Print Assumptions CachedStreamAcceptance.accepted.
Print Assumptions CachedStreamAcceptance.rejected.
