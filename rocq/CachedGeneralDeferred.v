(** Deferred checks against exact old prefix views reproduce the source
    declaration using syntactic backing alone, including after general
    inductive blocks have changed the final projection-table list. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot SourceIndex SourceCheckerSplit SourceCheckDecl SourceDeferredReassembly
  CachedState CachedInvariant CachedBlockStatic CachedKnotSimulation CachedExecutable CachedCheckedValues
  CachedDeclarationSimulation CachedIndexedValues.
Unset Implicit Arguments.
Module CachedGeneralDeferred.
Import BlockInstallation CachedState CachedInvariant.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Theorem source_run:forall env fe,CachedBlockStatic.Holds env->
  (forall n,SourceIndex.find fe n=Env_find env n)->(forall n,SourceIndex.findTable fe n=Env_findTable env n)->
  forall mode pins g hint out,SourceDeferredReassembly.ordinary g->
  SourceCheckerSplit.installHeader env(SourceCheckerSplit.header g)=ret tt->
  (SourceCheckerSplit.kind g<>SourceCheckerSplit.TheoremValue->
    SourceCheckerSplit.installValueGuards env(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)=ret tt)->
  CachedIndexedValues.runGroup mode fe g=ret(tt,out)->exists fuel,
  SourceCheckDecl.check mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins env(SourceDeferredReassembly.declaration g hint)=
    ret(mkEnv(SourceDeferredReassembly.info g hint::env_consts env)(env_tables env)).
Proof.
  intros env fe hs lookup tables mode pins g hint out ordinary hh old hr;unfold CachedIndexedValues.runGroup in hr;
    rewrite(CachedIndexedValues.group_reference fe env lookup)in hr.
  pose proof(CachedKnotSimulation.related env fe lookup tables(CachedBlockStatic.scopes env hs)
    (CachedBlockStatic.rules env hs)(CachedBlockStatic.rhs env hs)(CachedBlockStatic.projections env hs)CoreKnot.checkFuel mode)as calls.
  pose proof(CachedCheckedValues.deferred_value_guards _ env g empty out old hr)as hv.
  destruct(CachedDeclarationSimulation.group mode env _ calls empty g out(empty_state mode env)
    (CachedCheckedValues.header_frame env _ hh)(CachedCheckedValues.value_frame env _ _ hv)hr)as[ho[f hf]].
  exists f;eapply SourceDeferredReassembly.run;[exact ordinary|exact hh|exact old|exact hf].
Qed.
End CachedGeneralDeferred.
Print Assumptions CachedGeneralDeferred.source_run.
