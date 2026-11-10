(** Complete byte parsing and preparation feed the actual cached two-phase
    checker and reproduce a finite pure source fold, including general
    inductives. This operational theorem has no Supported restriction;
    unrestricted semantic model construction remains a separate result. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Frontend ExportC BlockInstall CoreReduction CoreKnot SourceIndex SourcePreparation SourceCheckDecl
  SourceEnvironmentPrefix SourceStaticClosure CachedState CachedBlockStatic CachedInstallDriver CachedPending
  CachedImmediate CachedConcreteFrontend CachedBytePipeline CachedTwoPhaseReplay CachedGeneralInstall CachedGeneralReplay.
Import ListNotations.
Unset Implicit Arguments.
Module CachedGeneralFrontend.
Import BlockInstallation.
Module D:=CachedInstallDriver.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Theorem declarations:forall mode pins ds env,CachedConcreteFrontend.declarations mode pins ds=inr env->exists fuel,
  SourceCheckDecl.checkDeclsPure mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins ds=ret env/\
  CachedBlockStatic.Holds env/\SourceEnvironmentPrefix.Unique env.
Proof.
  intros mode pins ds env hr;unfold CachedConcreteFrontend.declarations,CachedImmediate.declarations,D.checkDecls in hr.
  destruct(D.install(CachedImmediate.step mode CoreKnot.checkFuel pins(CachedConcreteFrontend.installer mode))ds D.initial)as[e|p]eqn:hi;[discriminate|].
  destruct(CachedPending.walk mode(D.environment p)(D.pendingChecks p))as[e|[]]eqn:hc;[discriminate|].
  inversion hr;subst env.
  destruct(CachedGeneralInstall.install ds mode CoreKnot.checkFuel pins 0 Env_empty[]p SourceStaticClosure.empty ltac:(constructor)hi)
    as[env[hf[hstatic[he hu]]]].
  rewrite hf,CachedTwoPhaseReplay.index_environment;rewrite hf in hc.
  destruct(CachedGeneralReplay.replay mode pins ds 0 Env_empty[]p env SourceStaticClosure.empty ltac:(constructor)hi hf hc)as[f hp].
  exists f;split;[exact hp|split;assumption].
Qed.
Theorem bytes:forall mode pins pre chunks env,CachedConcreteFrontend.run mode pins pre chunks=inr env->
  exists st fuel,ExportC.parseChunks chunks=inr st/\
    SourceCheckDecl.checkDeclsPure mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins(SourcePreparation.prepare pre(st_decls st))=ret env/\
    CachedBlockStatic.Holds env/\SourceEnvironmentPrefix.Unique env.
Proof.
  intros mode pins pre chunks env hr;unfold CachedConcreteFrontend.run,CachedBytePipeline.run in hr.
  destruct(ExportC.parseChunks chunks)as[e|st]eqn:hparse;[discriminate|].
  destruct(CachedBytePipeline.prepared mode pins(CachedConcreteFrontend.installer mode)pre(st_decls st))as[e|out]eqn:hcheck;[discriminate|].
  inversion hr;subst out.
  destruct(declarations mode pins(SourcePreparation.prepare pre(st_decls st))env hcheck)as[f hf].
  exists st,f;split;[reflexivity|exact hf].
Qed.
End CachedGeneralFrontend.
Print Assumptions CachedGeneralFrontend.bytes.
