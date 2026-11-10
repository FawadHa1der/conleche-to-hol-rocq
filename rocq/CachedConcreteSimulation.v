(** The concrete frontend's actual immediate installer is connected to
    the complete source dispatcher, with no Supported restriction. This
    supplies the step relation for general two-phase replay; semantic
    model construction and deferred-prefix geometry are separate proofs. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot SourceIndex SourceCheckDecl
  CachedState CachedInvariant CachedBlockStatic CachedBlockTail CachedImmediate CachedConcreteFrontend
  SourceStaticClosure CachedGeneralImmediate.
Unset Implicit Arguments.
Module CachedConcreteSimulation.
Import BlockInstallation CachedState CachedInvariant.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Theorem step:forall mode pins env d s fe out,CachedBlockStatic.Holds env->CSOK mode env s->
  CachedImmediate.step mode CoreKnot.checkFuel pins(CachedConcreteFrontend.installer mode)(SourceIndex.make env)d s=ret(fe,out)->
  exists fuel next,fe=SourceIndex.make next/\
    SourceCheckDecl.check mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins env d=ret next/\
    CachedBlockStatic.Holds next/\CSOK mode next(flushed out).
Proof.
  intros mode pins env d s fe out hs hc hr.
  destruct(CachedGeneralImmediate.step _ _ _ _ _ _ _ _ hs hc hr)as[f[next[hf[hp ho]]]].
  exists f,next;split;[exact hf|split;[exact hp|split;[eapply SourceStaticClosure.declaration;[exact hs|exact hp]|exact ho]]].
Qed.
End CachedConcreteSimulation.
Print Assumptions CachedConcreteSimulation.step.
