(** Actual complete phase-A installation establishes exact index geometry,
    static checker backing and uniqueness for arbitrary declaration streams. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall CoreKnot SourceIndex SourceCheckerSplit SourceDeferredReassembly
  SourceEnvironmentPrefix SourceGeneralPrefix SourceDeferredStatic SourceStaticClosure CachedState CachedInvariant CachedBlockStatic
  CachedBlockTail CachedImmediate CachedIndexedValues CachedDeclarationChecks CachedInstallDriver CachedInstallCases CachedGeneralGeometry.
Import ListNotations.
Unset Implicit Arguments.
Module CachedGeneralInstall.
Import BlockInstallation CachedState CachedInvariant CachedDeclarationChecks.
Module D:=CachedInstallDriver.
Module S:=SourceCheckerSplit.
Module G:=SourceGeneralPrefix.
Local Opaque CoreKnot.checkFuel.
Definition immediate mode fuel pins:=CachedImmediate.step mode fuel pins(CachedBlockTail.checkBlock mode fuel).
Definition Good env fe:=exists next,fe=SourceIndex.make next/\CachedBlockStatic.Holds next/\G.Extends env next/\SourceEnvironmentPrefix.Unique next.
Theorem step:forall mode fuel pins i env pend d fe pend' out,CachedBlockStatic.Holds env->SourceEnvironmentPrefix.Unique env->
  D.step(immediate mode fuel pins)i(SourceIndex.make env)pend d empty=ret((fe,pend'),out)->Good env fe.
Proof.
  intros mode fuel pins i env pend d fe pend' out hs hu hr.
  destruct(CachedInstallCases.deferred d)as[[g hint]|]eqn:hclass.
  - destruct(CachedInstallCases.installed _ _ _ _ _ _ _ _ _ _ _ hclass hr)as[hh[hv[hfe hpend]]].
    rewrite(CachedIndexedValues.header_reference _ env(SourceIndex.make_find env))in hh.
    assert(hv':S.kind g<>S.TheoremValue->S.installValueGuards env(S.header g)(S.value g)=ret tt).
    { intro hn;rewrite <-(CachedIndexedValues.guards_reference _ env(SourceIndex.make_find env));exact(hv hn). }
    exists(mkEnv(SourceDeferredReassembly.info g hint::env_consts env)(env_tables env));split;[rewrite hfe;apply SourceIndex.push_make|split].
    + exact(SourceDeferredStatic.installed env g hint hs hh hv').
    + assert(hfresh:Env_find env(ci_name(SourceDeferredReassembly.info g hint))=None).
      { rewrite SourceDeferredStatic.name;exact(SourceEnvironmentPrefix.header_fresh env _ hh). }
      split;[apply G.cons;exact hfresh|apply SourceEnvironmentPrefix.unique_cons;assumption].
  - rewrite(CachedInstallCases.immediate _ _ _ _ _ hclass)in hr.
    unfold D.keep in hr;apply bind_run in hr as[next[post[hi hr]]];inversion hr;subst next.
    exact(CachedGeneralGeometry.step _ _ _ _ _ _ _ _ hs hu hi(empty_state mode env)).
Qed.
Theorem declaration:forall mode fuel pins i env pend d p,CachedBlockStatic.Holds env->SourceEnvironmentPrefix.Unique env->
  D.declStep(immediate mode fuel pins)(D.mkAccumulator i(SourceIndex.make env)pend)d=inr p->Good env(D.environment p).
Proof.
  intros mode fuel pins i env pend d p hs hu hr;unfold D.declStep in hr;
    cbn[D.position D.environment D.pendingChecks]in hr.
  destruct(SourcePins.SourcePins.andPinOk d);[|discriminate].
  destruct(D.step(immediate mode fuel pins)i(SourceIndex.make env)pend d empty)as[e|[[fe pend']out]]eqn:hstep;[discriminate|].
  inversion hr;subst p;cbn[D.environment];eapply step;eassumption.
Qed.
Theorem install:forall ds mode fuel pins i env pend p,CachedBlockStatic.Holds env->SourceEnvironmentPrefix.Unique env->
  D.install(immediate mode fuel pins)ds(D.mkAccumulator i(SourceIndex.make env)pend)=inr p->Good env(D.environment p).
Proof.
  induction ds as[|d ds ih];intros mode fuel pins i env pend p hs hu hr.
  - inversion hr;subst p;exists env;split;[reflexivity|split;[exact hs|split;[apply G.reflexive|exact hu]]].
  - cbn[D.install]in hr;destruct(D.declStep(immediate mode fuel pins)(D.mkAccumulator i(SourceIndex.make env)pend)d)as[e|next]eqn:hd;[discriminate|].
    destruct(declaration _ _ _ _ _ _ _ _ hs hu hd)as[env'[hf[hstatic[he hunique]]]].
    destruct next as[j fe pending];cbn[D.environment]in hf;subst fe.
    destruct(ih mode fuel pins j env' pending p hstatic hunique hr)as[env''[hf'[hstatic'[he' hunique']]]].
    exists env'';split;[exact hf'|split;[exact hstatic'|split;[eapply G.transitive;[exact he|exact he']|exact hunique']]].
Qed.
End CachedGeneralInstall.
Print Assumptions CachedGeneralInstall.install.
