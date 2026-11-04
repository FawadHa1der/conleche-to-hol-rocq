(** Phase-A index and prefix geometry is proved before semantic replay of
    pending values. Every install remains a full sequential index, keeps
    the exact old environment suffix and preserves name uniqueness. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreKnot SourceIndex SourceDeclarationAcceptance SourceEnvironmentPrefix
  CachedState CachedDeclarationChecks CachedIndexedValues CachedInstallDriver CachedImmediate CachedImmediateGeometry.
Import ListNotations.
Unset Implicit Arguments.
Module CachedInstallGeometry.
Import BlockInstallation CachedState CachedDeclarationChecks SourceEnvironmentPrefix CachedImmediateGeometry.
Local Opaque CoreKnot.checkFuel.
Lemma value_fresh:forall env cv value s out,CachedInstallDriver.valueGuards(SourceIndex.make env)cv value s=ret(tt,out)->
  Env_find env(cv_name cv)=None.
Proof.
  intros env cv value s out h;unfold CachedInstallDriver.valueGuards in h.
  apply bind_run in h as[[][post[hflush h]]];apply bind_run in h as[[][post'[hh h]]];apply lift_run in hh as[hh he].
  rewrite(CachedIndexedValues.header_reference _ env(SourceIndex.make_find env))in hh;exact(header_fresh env cv hh).
Qed.
Lemma kept:forall immediate env pend d s fe pend' out,
  (forall next post,immediate(SourceIndex.make env)d s=ret(next,post)->Good env next)->
  CachedInstallDriver.keep immediate(SourceIndex.make env)pend d s=ret((fe,pend'),out)->Good env fe.
Proof.
  intros immediate env pend d s fe pend' out hg hr;unfold CachedInstallDriver.keep in hr;
    apply bind_run in hr as[next[post[hi hr]]];inversion hr;subst fe;exact(hg next post hi).
Qed.
Theorem step:forall mode fuel pins installBlock i env pend d s fe pend' out,
  SourceDeclarationAcceptance.Supported d->
  CachedInstallDriver.step(CachedImmediate.step mode fuel pins installBlock)i(SourceIndex.make env)pend d s=ret((fe,pend'),out)->Good env fe.
Proof.
  intros mode fuel pins installBlock i env pend d s fe pend' out hd hr.
  assert(hkeep:forall d,SourceDeclarationAcceptance.Supported d->
    CachedInstallDriver.keep(CachedImmediate.step mode fuel pins installBlock)(SourceIndex.make env)pend d s=ret((fe,pend'),out)->Good env fe).
  { intros decl hdecl hk;eapply kept;[|exact hk];intros next post hi;eapply CachedImmediateGeometry.step;[exact hdecl|exact hi]. }
  destruct d as[cv|cv value hint|cv value|cv value|kind|block np|k cv];cbn[CachedInstallDriver.step]in hr.
  - apply(hkeep(DeclAxiom cv)I hr).
  - destruct(Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames ||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames).
    + exact(hkeep(DeclDefn cv value hint)I hr).
    + apply bind_run in hr as[[][post[hg hr]]];inversion hr;subst fe;apply push;exact(value_fresh env cv value s post hg).
  - apply bind_run in hr as[[][post[hfl hr]]];apply bind_run in hr as[[][post'[hh hr]]].
    apply lift_run in hh as[hh he];inversion hr;subst fe;apply push.
    rewrite(CachedIndexedValues.header_reference _ env(SourceIndex.make_find env))in hh;exact(header_fresh env cv hh).
  - destruct(Name_mem(cv_name cv)SourceTrustStage.SourceTrustStage.reduceOpNames).
    + exact(hkeep(DeclOpaque cv value)I hr).
    + apply bind_run in hr as[[][post[hg hr]]];inversion hr;subst fe;apply push;exact(value_fresh env cv value s post hg).
  - exact(hkeep(DeclBasis kind)I hr).
  - exact(hkeep(DeclInd block np)hd hr).
  - exact(hkeep(DeclQuot k cv)I hr).
Qed.
Theorem declaration:forall mode fuel pins installBlock i env pend d p,
  SourceDeclarationAcceptance.Supported d->
  CachedInstallDriver.declStep(CachedImmediate.step mode fuel pins installBlock)
    (CachedInstallDriver.mkAccumulator i(SourceIndex.make env)pend)d=inr p->
  Good env(CachedInstallDriver.environment p).
Proof.
  intros mode fuel pins installBlock i env pend d p hd hr;unfold CachedInstallDriver.declStep in hr.
  cbn[CachedInstallDriver.position CachedInstallDriver.environment CachedInstallDriver.pendingChecks]in hr.
  destruct(SourcePins.SourcePins.andPinOk d);[|discriminate].
  destruct(CachedInstallDriver.step(CachedImmediate.step mode fuel pins installBlock)i(SourceIndex.make env)pend d empty)
    as[e|[[fe pend']out]]eqn:hs;[discriminate|inversion hr;subst p;cbn[CachedInstallDriver.environment]].
  eapply step;[exact hd|exact hs].
Qed.
Theorem install:forall ds mode fuel pins installBlock i env pend p,
  Forall SourceDeclarationAcceptance.Supported ds->
  CachedInstallDriver.install(CachedImmediate.step mode fuel pins installBlock)ds
    (CachedInstallDriver.mkAccumulator i(SourceIndex.make env)pend)=inr p->
  Good env(CachedInstallDriver.environment p).
Proof.
  induction ds as[|d ds ih];intros mode fuel pins installBlock i env pend p hd hr.
  - inversion hr;subst p;apply same.
  - inversion hd as[|x xs hd' hds];subst;cbn[CachedInstallDriver.install]in hr.
    destruct(CachedInstallDriver.declStep(CachedImmediate.step mode fuel pins installBlock)
      (CachedInstallDriver.mkAccumulator i(SourceIndex.make env)pend)d)as[e|next]eqn:hs;[discriminate|].
    destruct(declaration mode fuel pins installBlock i env pend d next hd' hs)as[env'[hf[he hu]]].
    destruct next as[j fe pending];cbn[CachedInstallDriver.environment]in hf;subst fe.
    destruct(ih mode fuel pins installBlock j env' pending p hds hr)as[env''[hf'[he' hu']]].
    exists env'';split;[exact hf'|split;[eapply transitive;[exact he|exact he']|intro hn;apply hu',hu;exact hn]].
Qed.
End CachedInstallGeometry.
Print Assumptions CachedInstallGeometry.install.
