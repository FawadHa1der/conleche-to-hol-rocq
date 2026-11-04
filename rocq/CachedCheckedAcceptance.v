(** Primitive-foundation acceptance for actual shared-state declaration
    checking and deferred value groups. Guards supply frames, the complete
    cached knot supplies query simulation, and the existing accepted-prefix
    invariant supplies source semantics. General inductive prefixes remain
    outside this basis-backed invariant. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall CoreReduction CoreKnot SourceIndex SourceValues SourceCheckerSplit SourcePartialInvariant SourceFoldFalse
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedPartialScopes CachedExecutable CachedKnotSimulation
  CachedDeclarationChecks CachedDeclarationSimulation CachedCheckedValues.
Unset Implicit Arguments.
Module CachedCheckedAcceptance.
Import BlockInstallation CachedState CachedInvariant.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(m:EnvModel env).
Hypothesis prefix:SourcePartialInvariant.Holds C M H env m.
Variable fe:SourceIndex.Indexed.
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis tables:forall n,SourceIndex.findTable fe n=Env_findTable env n.
Lemma related:forall mode fuel,CachedFramedCalls.Related mode env(CachedExecutable.knot mode fe fuel).
Proof.
  intros mode fuel;apply CachedKnotSimulation.related;[exact lookup|exact tables| | | |].
  - exact(SourcePartialInvariant.scoped C M H env m prefix).
  - apply CachedPartialScopes.rules;exact(SourcePartialInvariant.shape C M H env m prefix).
  - apply CachedPartialScopes.rhs;exact(SourcePartialInvariant.shape C M H env m prefix).
  - apply CachedPartialScopes.projections;exact(SourcePartialInvariant.tables C M H env m prefix).
Qed.
Theorem checked:forall mode cachedFuel s cv val out,verifiedChecks mode=true->CSOK mode env s->
  CachedCheckedValues.check(CachedExecutable.knot mode fe cachedFuel)env cv val s=ret(tt,out)->
  CSOK mode env out /\forall phi rho,WellDenoted(em_cval m)env phi rho val /\
    interp(em_cval m)env phi rho val ∈ˢ interp(em_cval m)env phi rho(cv_type cv).
Proof.
  intros mode cachedFuel s cv val out verified hs hr.
  destruct(CachedCheckedValues.pair mode env _(related mode cachedFuel)s cv val out hs hr)as[ho[f[hc hv]]].
  split;[exact ho|intros phi rho].
  exact(SourceValues.value_typed env m(CoreKnot.pureKnot mode f)
    (fun psi=>SourcePartialInvariant.core C M H env m prefix psi f mode verified)cv val hc hv phi rho).
Qed.
Theorem deferred:forall mode cachedFuel s g out,verifiedChecks mode=true->CSOK mode env s->
  SourceCheckerSplit.installHeader env(SourceCheckerSplit.header g)=ret tt->
  (SourceCheckerSplit.kind g<>SourceCheckerSplit.TheoremValue->
    SourceCheckerSplit.installValueGuards env(SourceCheckerSplit.header g)(SourceCheckerSplit.value g)=ret tt)->
  CachedDeclarationChecks.groupI(CachedExecutable.knot mode fe cachedFuel)env g s=ret(tt,out)->
  CSOK mode env out /\forall phi rho,WellDenoted(em_cval m)env phi rho(SourceCheckerSplit.value g) /\
    interp(em_cval m)env phi rho(SourceCheckerSplit.value g) ∈ˢ interp(em_cval m)env phi rho(cv_type(SourceCheckerSplit.header g)).
Proof.
  intros mode cachedFuel s g out verified hs hh old hr.
  pose proof(CachedCheckedValues.deferred_value_guards _ env g s out old hr)as hv.
  destruct(CachedDeclarationSimulation.group mode env _(related mode cachedFuel)s g out hs
    (CachedCheckedValues.header_frame env _ hh)(CachedCheckedValues.value_frame env _ _ hv)hr)as[ho[f hf]].
  destruct(SourceCheckerSplit.reassemble(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env g hh(fun _=>hv)hf)as[hc hval].
  split;[exact ho|intros phi rho].
  exact(SourceValues.value_typed env m(CoreKnot.pureKnot mode f)
    (fun psi=>SourcePartialInvariant.core C M H env m prefix psi f mode verified)_ _ hc hval phi rho).
Qed.
Theorem false_rejected:forall mode cachedFuel s cv val,verifiedChecks mode=true->CSOK mode env s->
  cv_type cv=EConst falseName nil->exists error,
    CachedCheckedValues.check(CachedExecutable.knot mode fe cachedFuel)env cv val s=inl error.
Proof.
  intros mode cachedFuel s cv val verified hs ht.
  destruct(CachedCheckedValues.check(CachedExecutable.knot mode fe cachedFuel)env cv val s)as[error|[[]out]]eqn:hr;
    [exists error;reflexivity|exfalso].
  destruct(CachedCheckedValues.pair mode env _(related mode cachedFuel)s cv val out hs hr)as[ho[f[hc hv]]].
  exact(SourceFoldFalse.value_impossible C M H f mode verified env m prefix cv val ht hc hv).
Qed.
End Foundation.
End CachedCheckedAcceptance.
Print Assumptions CachedCheckedAcceptance.checked.
Print Assumptions CachedCheckedAcceptance.deferred.
Print Assumptions CachedCheckedAcceptance.false_rejected.
