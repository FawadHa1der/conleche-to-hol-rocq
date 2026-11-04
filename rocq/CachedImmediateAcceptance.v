(** Basis-backed immediate declaration soundness for the actual cached
    dispatcher. General block recognition remains outside Supported;
    all native, axiom, reduce, basis and quotient branches are included. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall CoreReduction CoreKnot
  SourceIndex SourceCheckDecl SourceInductiveStage SourcePartialInvariant SourceReduceInvariant SourceDeclarationAcceptance
  CachedState CachedInvariant CachedExecutable CachedFramedCalls CachedCheckedAcceptance CachedAxiomStage CachedBasisStage
  CachedQuotientStage CachedReduceStage CachedNatDefinitionStage CachedImmediate.
Unset Implicit Arguments.
Module CachedImmediateAcceptance.
Import BlockInstallation CachedState CachedInvariant.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Simulation.
Variables(mode:CheckMode)(cachedFuel:nat)(env:Env).
Let r:=CachedExecutable.knot mode(SourceIndex.make env)cachedFuel.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Hypothesis scopes:SourceScopes.SourceScopes.Scoped env.
Theorem success:forall pins installBlock d s fe out,SourceDeclarationAcceptance.Supported d->CSOK mode env s->
  CachedImmediate.check mode cachedFuel pins installBlock(SourceIndex.make env)d s=ret(fe,out)->
  CSOK mode env out/\exists fuel env',fe=SourceIndex.make env'/\
    SourceCheckDecl.check mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins env d=ret env'.
Proof.
  intros pins installBlock d s fe out hd hs hr;destruct d as[cv|cv value hint|cv value|cv value|kind|block np|k cv];cbn[CachedImmediate.check]in hr.
  - exact(CachedAxiomStage.success mode env r calls s cv fe out hs hr).
  - destruct(CachedNatDefinitionStage.success mode env r calls scopes pins s cv value hint fe out hs hr)as[ho[hfe[f hc]]].
    split;[exact ho|exists f,(mkEnv(CIDefn cv value hint::env_consts env)(env_tables env));split;[rewrite hfe;apply SourceIndex.push_make|exact hc]].
  - discriminate.
  - destruct(CachedReduceStage.success mode env r calls s cv value fe out hs hr)as[ho[hfe[f hc]]].
    split;[exact ho|exists f,(mkEnv(CIAxiom cv::env_consts env)(env_tables env));split;[rewrite hfe;apply SourceIndex.push_make|exact hc]].
  - destruct(CachedBasisStage.success env kind s fe out hr)as[-> [env'[hf hc]]].
    split;[exact hs|exists 0,env';split;assumption].
  - destruct hd as[kind hkind];unfold CachedImmediate.inductive in hr;rewrite hkind in hr.
    destruct(CachedBasisStage.success env kind s fe out hr)as[-> [env'[hf hc]]].
    split;[exact hs|exists 0,env';split;[exact hf|]].
    cbn[SourceCheckDecl.check];unfold SourceInductiveStage.inductive;rewrite hkind;exact hc.
  - destruct(CachedQuotientStage.success env k cv s fe out hr)as[-> [env'[hf hc]]].
    split;[exact hs|exists 0,env';split;assumption].
Qed.
End Simulation.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem installed:forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m->SourceReduceInvariant.Certified env m->
  forall mode fuel pins installBlock d s fe out,verifiedChecks mode=true->SourceDeclarationAcceptance.Supported d->CSOK mode env s->
  CachedImmediate.check mode fuel pins installBlock(SourceIndex.make env)d s=ret(fe,out)->
  CSOK mode env out/\exists env',fe=SourceIndex.make env'/\exists model:EnvModel env',
    SourcePartialInvariant.Holds C M H env' model/\SourceReduceInvariant.Certified env' model.
Proof.
  intros env m old cert mode fuel pins installBlock d s fe out verified hd hs hr.
  pose proof(CachedCheckedAcceptance.related C M H env m old(SourceIndex.make env)
    (SourceIndex.make_find env)(SourceIndex.make_table env)mode fuel)as calls.
  destruct(success mode fuel env calls(SourcePartialInvariant.scoped C M H env m old)pins installBlock d s fe out hd hs hr)
    as[ho[f[env'[hf hc]]]].
  destruct(SourceDeclarationAcceptance.step C M H f mode pins verified env m old cert d env' hd hc)as[model hm].
  split;[exact ho|exists env';split;[exact hf|exists model;exact hm]].
Qed.
Theorem fresh:forall env(m:EnvModel env),SourcePartialInvariant.Holds C M H env m->SourceReduceInvariant.Certified env m->
  forall mode fuel pins installBlock d fe out,verifiedChecks mode=true->SourceDeclarationAcceptance.Supported d->
  CachedImmediate.step mode fuel pins installBlock(SourceIndex.make env)d empty=ret(fe,out)->
  exists env',fe=SourceIndex.make env'/\exists model:EnvModel env',
    SourcePartialInvariant.Holds C M H env' model/\SourceReduceInvariant.Certified env' model.
Proof.
  intros env m old cert mode fuel pins installBlock d fe out verified hd hr.
  rewrite CachedImmediate.flush_before_check in hr;change(flushed empty)with empty in hr.
  exact(proj2(installed env m old cert mode fuel pins installBlock d empty fe out verified hd(empty_state mode env)hr)).
Qed.
End Foundation.
End CachedImmediateAcceptance.
Print Assumptions CachedImmediateAcceptance.installed.
Print Assumptions CachedImmediateAcceptance.fresh.
