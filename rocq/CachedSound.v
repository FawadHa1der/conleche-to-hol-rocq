(** Semantic soundness of the actual memoized six-slot executable. A cache
    hit or miss uses the finite source witness proved by the closed knot
    simulation; no recursive cached-call premise remains. *)
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall SourceIndex
  CoreReduction CoreKnot SourceFrame SourceClaims SourceKnot SourceScopes SourceProjectionFrames
  CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedStoredFrames CachedIotaFrames
  CachedExecutable CachedKnotSimulation.
Unset Implicit Arguments.
Module CachedSound.
Import BlockInstallation SourceFrame CachedState CachedInvariant.
Section Soundness.
Context{V:Type}`{ST:SetTheory V}.
Variables(env:Env)(m:EnvModel env)(phi:Name->nat)(mode:CheckMode).
Record Sound(r:CachedCoreCalls.CoreFnsI):Prop:={
  core:forall cheap s d e v out,CSOK mode env s->Frame d e->
    CachedCoreCalls.whnfCore r cheap d e s=ret(v,out)->CSOK mode env out /\SourceClaims.Red env m phi d e v;
  normal:forall s d e v out,CSOK mode env s->Frame d e->
    CachedCoreCalls.whnf r d e s=ret(v,out)->CSOK mode env out /\SourceClaims.Red env m phi d e v;
  inference:forall s d e T out,CSOK mode env s->Frame d e->
    CachedCoreCalls.infer r d e s=ret(T,out)->CSOK mode env out /\SourceClaims.Full env m phi d e T;
  comparison:forall s d a b out,CSOK mode env s->Frame d a->Frame d b->
    CachedCoreCalls.defeq r d a b s=ret(true,out)->CSOK mode env out /\SourceClaims.DefEq env m phi d a b;
  eagerComparison:forall s d a b out,CSOK mode env s->Frame d a->Frame d b->
    CachedCoreCalls.defeqE r d a b s=ret(true,out)->CSOK mode env out /\SourceClaims.DefEq env m phi d a b;
  inferenceIO:forall s d e T out,CSOK mode env s->Frame d e->
    CachedCoreCalls.inferIO r d e s=ret(T,out)->CSOK mode env out /\SourceClaims.IO env m phi d e T
}.
Theorem related:forall r,CachedFramedCalls.Related mode env r->
  (forall fuel,SourceKnot.Sound env m phi(CoreKnot.pureKnot mode fuel))->Sound r.
Proof.
  intros r related source;constructor.
  - intros cheap s d e v out hs he hr.
    destruct(CachedFramedCalls.core mode env r related cheap s d e hs he v out hr)as[ho[hf[fuel hp]]].
    split;[exact ho|apply(SourceKnot.core_sound env m phi _(source fuel)cheap d e v)].
    destruct cheap;exact hp.
  - intros s d e v out hs he hr.
    destruct(CachedFramedCalls.normal mode env r related s d e hs he v out hr)as[ho[hf[fuel hp]]].
    split;[exact ho|exact(SourceKnot.whnf_sound env m phi _(source fuel)d e v hp)].
  - intros s d e T out hs he hr.
    destruct(CachedFramedCalls.inference mode env r related s d e hs he T out hr)as[ho[hf[fuel hp]]].
    split;[exact ho|exact(SourceKnot.infer_sound env m phi _(source fuel)d e T hp)].
  - intros s d a b out hs ha hb hr.
    destruct(CachedFramedCalls.comparison mode env r related s d a b hs ha hb true out hr)as[ho[fuel hp]].
    split;[exact ho|exact(SourceKnot.defeq_sound env m phi _(source fuel)d a b hp)].
  - intros s d a b out hs ha hb hr.
    destruct(CachedFramedCalls.eagerComparison mode env r related s d a b hs ha hb true out hr)as[ho[fuel hp]].
    split;[exact ho|exact(SourceKnot.eager_sound env m phi _(source fuel)d a b hp)].
  - intros s d e T out hs he hr.
    destruct(CachedFramedCalls.inferenceIO mode env r related s d e hs he T out hr)as[ho[hf[fuel hp]]].
    split;[exact ho|exact(SourceKnot.io_sound env m phi _(source fuel)d e T hp)].
Qed.
Theorem knot:forall fe,
  (forall n,SourceIndex.find fe n=Env_find env n)->
  (forall n,SourceIndex.findTable fe n=Env_findTable env n)->
  SourceScopes.Scoped env->CachedStoredFrames.RulesScope env->CachedIotaFrames.RhsScope env->SourceProjectionFrames.Scoped env->
  (forall fuel,SourceKnot.Sound env m phi(CoreKnot.pureKnot mode fuel))->
  forall fuel,Sound(CachedExecutable.knot mode fe fuel).
Proof.
  intros fe lookup tables scopes rules rhs projections source fuel;apply related;[|exact source].
  exact(CachedKnotSimulation.related env fe lookup tables scopes rules rhs projections fuel mode).
Qed.
End Soundness.
End CachedSound.
Print Assumptions CachedSound.knot.
