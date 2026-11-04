(** Reconstruct the source declaration fold from actual two-phase cached
    acceptance. Phase-A geometry is established independently, then phase-B
    checks are interpreted in their exact original prefixes. The result
    covers the basis-backed declaration scope, not general inductives. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall CoreReduction CoreKnot
  SourceIndex SourceCheckerSplit SourceCheckDecl SourcePartialInvariant SourceReduceInvariant SourceDeclarationAcceptance
  SourceEnvironmentPrefix SourceDeferredReassembly SourceDeclarationFuel
  CachedState CachedInvariant CachedDeclarationChecks CachedIndexedValues CachedPending CachedInstallDriver
  CachedCheckedAcceptance CachedImmediate CachedImmediateAcceptance CachedInstallGeometry CachedInstallCases
  CachedPendingPreservation CachedDeferredAcceptance.
Import ListNotations.
Unset Implicit Arguments.
Module CachedTwoPhaseReplay.
Import BlockInstallation CachedState CachedInvariant CachedDeclarationChecks SourceEnvironmentPrefix.
Module D:=CachedInstallDriver.
Module Pnd:=CachedPending.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Lemma index_environment:forall env,SourceIndex.environment(SourceIndex.make env)=env.
Proof. intro;unfold SourceIndex.make;rewrite SourceIndex.build_spec;reflexivity. Qed.
Lemma index_injective:forall a b,SourceIndex.make a=SourceIndex.make b->a=b.
Proof. intros a b h;apply(f_equal SourceIndex.environment)in h;rewrite !index_environment in h;exact h. Qed.
Lemma visibility:forall env,SourceIndex.visibleBelow(SourceIndex.make env)=length(env_consts env).
Proof. intro;unfold SourceIndex.make;rewrite SourceIndex.build_spec;reflexivity. Qed.
Lemma extension:forall ds mode pins installBlock i env pend final global,
  Forall SourceDeclarationAcceptance.Supported ds->
  D.install(CachedImmediate.step mode CoreKnot.checkFuel pins installBlock)ds(D.mkAccumulator i(SourceIndex.make env)pend)=inr final->
  D.environment final=SourceIndex.make global->Extends env global.
Proof.
  intros ds mode pins installBlock i env pend final global hd hr hf.
  destruct(CachedInstallGeometry.install ds mode CoreKnot.checkFuel pins installBlock i env pend final hd hr)as[next[he[hx hu]]].
  rewrite hf in he;apply index_injective in he;subst next;exact hx.
Qed.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet)(installBlock:CachedImmediate.BlockInstaller).
Hypothesis verified:verifiedChecks mode=true.
Let immediate:=CachedImmediate.step mode CoreKnot.checkFuel pins installBlock.
Theorem replay:forall ds i env pend final global(m:EnvModel env),
  SourcePartialInvariant.Holds C M H env m->SourceReduceInvariant.Certified env m->
  Forall SourceDeclarationAcceptance.Supported ds->
  D.install immediate ds(D.mkAccumulator i(SourceIndex.make env)pend)=inr final->
  D.environment final=SourceIndex.make global->Unique global->Pnd.walk mode(SourceIndex.make global)(D.pendingChecks final)=inr tt->
  exists fuel,SourceCheckDecl.fold mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins env ds=ret global/\
    exists model:EnvModel global,SourcePartialInvariant.Holds C M H global model/\SourceReduceInvariant.Certified global model.
Proof.
  induction ds as[|d ds ih];intros i env pend final global m old cert hd hr hfinal unique checked.
  - inversion hr;subst final;cbn[D.environment]in hfinal;apply index_injective in hfinal;subst global.
    exists 0;split;[reflexivity|exists m;auto].
  - pose proof(extension(d::ds)mode pins installBlock i env pend final global hd hr hfinal)as oldPrefix.
    inversion hd as[|x xs hd' hds];subst;cbn[D.install]in hr.
    destruct(D.declStep immediate(D.mkAccumulator i(SourceIndex.make env)pend)d)as[e|next]eqn:hstep;[discriminate|].
    unfold D.declStep in hstep;cbn[D.position D.environment D.pendingChecks]in hstep.
    destruct(SourcePins.SourcePins.andPinOk d);[|discriminate].
    destruct(D.step immediate i(SourceIndex.make env)pend d empty)as[e|[[nextFe nextPend]post]]eqn:hphase;[discriminate|].
    inversion hstep;subst next.
    assert(nextModel:exists f env',nextFe=SourceIndex.make env'/\
      SourceCheckDecl.check mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))pins env d=ret env'/\
      exists nextModel:EnvModel env',SourcePartialInvariant.Holds C M H env' nextModel/\SourceReduceInvariant.Certified env' nextModel).
    { destruct(CachedInstallCases.deferred d)as[[vg hint]|]eqn:hclass.
      - destruct(CachedInstallCases.chosen d vg hint hclass)as[hdecl ordinary].
        destruct(CachedInstallCases.installed immediate i(SourceIndex.make env)pend d vg hint empty nextFe nextPend post hclass hphase)
          as[hh[hv[hfe hp]]].
        set(pc:=CachedInstallCases.record i(SourceIndex.make env)vg).
        assert(hpc:In pc nextPend).
        { rewrite hp;apply in_or_app;right;left;reflexivity. }
        pose proof(CachedPendingPreservation.install ds immediate(D.mkAccumulator(S i)nextFe nextPend)final hr pc hpc)as member.
        destruct(CachedPendingPreservation.checked mode(SourceIndex.make global)(D.pendingChecks final)pc checked member)as[out hgroup].
        rewrite Pnd.fresh_reference in hgroup;unfold pc,CachedInstallCases.record in hgroup;
          cbn[Pnd.visibility Pnd.group]in hgroup;rewrite visibility in hgroup.
        rewrite(CachedIndexedValues.header_reference _ env(SourceIndex.make_find env))in hh.
        assert(hv':SourceCheckerSplit.kind vg<>SourceCheckerSplit.TheoremValue->
          SourceCheckerSplit.installValueGuards env(SourceCheckerSplit.header vg)(SourceCheckerSplit.value vg)=ret tt).
        { intro hn;rewrite <-(CachedIndexedValues.guards_reference _ env(SourceIndex.make_find env));exact(hv hn). }
        destruct(CachedDeferredAcceptance.installed C M H env m old
          (SourceIndex.restrictTo(SourceIndex.make global)(length(env_consts env)))
          (indexed_lookup env global oldPrefix unique)(indexed_table env global oldPrefix unique)
          cert mode pins vg hint out verified ordinary hh hv' hgroup)as[f[hcheck[model hm]]].
        exists f,(mkEnv(SourceDeferredReassembly.info vg hint::env_consts env)(env_tables env));split.
        + rewrite hfe;apply SourceIndex.push_make.
        + split;[rewrite hdecl;exact hcheck|exists model;exact hm].
      - rewrite(CachedInstallCases.immediate immediate i(SourceIndex.make env)pend d hclass)in hphase.
        unfold D.keep in hphase;apply bind_run in hphase as[fe[st[hi hp]]];inversion hp;subst fe.
        unfold immediate in hi;rewrite CachedImmediate.flush_before_check in hi;change(flushed empty)with empty in hi.
        pose proof(CachedCheckedAcceptance.related C M H env m old(SourceIndex.make env)
          (SourceIndex.make_find env)(SourceIndex.make_table env)mode CoreKnot.checkFuel)as calls.
        destruct(CachedImmediateAcceptance.success mode CoreKnot.checkFuel env calls(SourcePartialInvariant.scoped C M H env m old)
          pins installBlock d empty nextFe st hd'(empty_state mode env)hi)as[ho[f[env'[hf hc]]]].
        destruct(SourceDeclarationAcceptance.step C M H f mode pins verified env m old cert d env' hd' hc)as[model hm].
        exists f,env';split;[exact hf|split;[exact hc|exists model;exact hm]]. }
    destruct nextModel as[f[env'[hf[hc[model[hm hcert]]]]]];rewrite hf in hr.
    destruct(ih(S i)env' nextPend final global model hm hcert hds hr hfinal unique checked)as[g[hfold[globalModel hgm]]].
    exists(Nat.max f g);split;[|exists globalModel;exact hgm].
    cbn[SourceCheckDecl.fold];rewrite(SourceDeclarationFuel.declaration mode f(Nat.max f g)(Nat.le_max_l f g)pins env d hd' env' hc).
    cbn[bind ret];exact(SourceDeclarationFuel.fold mode g(Nat.max f g)(Nat.le_max_r f g)ds pins env' hds global hfold).
Qed.
End Foundation.
End CachedTwoPhaseReplay.
Print Assumptions CachedTwoPhaseReplay.replay.
