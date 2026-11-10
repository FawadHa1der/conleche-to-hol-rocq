(** Complete actual sequential two-phase cached execution reproduces one
    finite pure source fold for arbitrary declarations. Syntax backing and
    exact prefix/table visibility replace the earlier basis-only model
    premise. Semantic soundness of the unrestricted fold is separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot SourceIndex SourceCheckerSplit SourceCheckDecl
  SourceDeferredReassembly SourceStaticClosure SourceGeneralFuel SourceEnvironmentPrefix SourceGeneralPrefix
  CachedState CachedInvariant CachedBlockStatic CachedDeclarationChecks CachedIndexedValues CachedPending CachedInstallDriver
  CachedImmediate CachedInstallCases CachedPendingPreservation CachedTwoPhaseReplay
  CachedGeneralImmediate CachedGeneralInstall CachedGeneralDeferred.
Import ListNotations.
Unset Implicit Arguments.
Module CachedGeneralReplay.
Import BlockInstallation CachedState CachedInvariant CachedDeclarationChecks.
Module D:=CachedInstallDriver.
Module Pnd:=CachedPending.
Module G:=SourceGeneralPrefix.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Replay.
Variables(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Let immediate:=CachedGeneralInstall.immediate mode CoreKnot.checkFuel pins.
Theorem replay:forall ds i env pend final global,CachedBlockStatic.Holds env->SourceEnvironmentPrefix.Unique env->
  D.install immediate ds(D.mkAccumulator i(SourceIndex.make env)pend)=inr final->
  D.environment final=SourceIndex.make global->Pnd.walk mode(SourceIndex.make global)(D.pendingChecks final)=inr tt->
  exists fuel,SourceCheckDecl.fold mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))pins env ds=ret global.
Proof.
  induction ds as[|d ds ih];intros i env pend final global hs hu hr hfinal checked.
  - inversion hr;subst final;cbn[D.environment]in hfinal;apply CachedTwoPhaseReplay.index_injective in hfinal;subst global;exists 0;reflexivity.
  - destruct(CachedGeneralInstall.install(d::ds)mode CoreKnot.checkFuel pins i env pend final hs hu hr)
      as[global'[hfglobal[hsglobal[oldPrefix unique]]]].
    rewrite hfinal in hfglobal;apply CachedTwoPhaseReplay.index_injective in hfglobal;subst global'.
    cbn[D.install]in hr;destruct(D.declStep immediate(D.mkAccumulator i(SourceIndex.make env)pend)d)as[e|next]eqn:hstep;[discriminate|].
    pose proof(CachedGeneralInstall.declaration _ _ _ _ _ _ _ _ hs hu hstep)as nextGeometry.
    unfold D.declStep in hstep;cbn[D.position D.environment D.pendingChecks]in hstep.
    destruct(SourcePins.SourcePins.andPinOk d);[|discriminate].
    destruct(D.step immediate i(SourceIndex.make env)pend d empty)as[e|[[nextFe nextPend]post]]eqn:hphase;[discriminate|].
    inversion hstep;subst next.
    assert(nextRun:exists f env',nextFe=SourceIndex.make env'/\
      SourceCheckDecl.check mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))pins env d=ret env').
    { destruct(CachedInstallCases.deferred d)as[[vg hint]|]eqn:hclass.
      - destruct(CachedInstallCases.chosen d vg hint hclass)as[hdecl ordinary].
        destruct(CachedInstallCases.installed immediate i(SourceIndex.make env)pend d vg hint empty nextFe nextPend post hclass hphase)
          as[hh[hv[hfe hp]]].
        set(pc:=CachedInstallCases.record i(SourceIndex.make env)vg).
        assert(hpc:In pc nextPend)by(rewrite hp;apply in_or_app;right;left;reflexivity).
        pose proof(CachedPendingPreservation.install ds immediate(D.mkAccumulator(S i)nextFe nextPend)final hr pc hpc)as member.
        destruct(CachedPendingPreservation.checked mode(SourceIndex.make global)(D.pendingChecks final)pc checked member)as[out hgroup].
        rewrite Pnd.fresh_reference in hgroup;unfold pc,CachedInstallCases.record in hgroup;
          cbn[Pnd.visibility Pnd.group]in hgroup;rewrite CachedTwoPhaseReplay.visibility in hgroup.
        rewrite(CachedIndexedValues.header_reference _ env(SourceIndex.make_find env))in hh.
        assert(hv':SourceCheckerSplit.kind vg<>SourceCheckerSplit.TheoremValue->
          SourceCheckerSplit.installValueGuards env(SourceCheckerSplit.header vg)(SourceCheckerSplit.value vg)=ret tt).
        { intro hn;rewrite <-(CachedIndexedValues.guards_reference _ env(SourceIndex.make_find env));exact(hv hn). }
        destruct(CachedGeneralDeferred.source_run env(SourceIndex.restrictTo(SourceIndex.make global)(length(env_consts env)))hs
          (G.indexed_lookup env global oldPrefix unique)(G.indexed_table env global oldPrefix unique)
          mode pins vg hint out ordinary hh hv' hgroup)as[f hcheck].
        exists f,(mkEnv(SourceDeferredReassembly.info vg hint::env_consts env)(env_tables env));split.
        + rewrite hfe;apply SourceIndex.push_make.
        + rewrite hdecl;exact hcheck.
      - rewrite(CachedInstallCases.immediate immediate i(SourceIndex.make env)pend d hclass)in hphase.
        unfold D.keep in hphase;apply bind_run in hphase as[fe[st[hi hp]]];inversion hp;subst fe.
        destruct(CachedGeneralImmediate.step _ _ _ _ _ _ _ _ hs(empty_state mode env)hi)as[f[env'[hf[hc ho]]]].
        exists f,env';split;assumption. }
    destruct nextRun as[f[env'[hf hc]]].
    destruct nextGeometry as[env''[hfe[hstatic[he hunique]]]].
    cbn[D.environment]in hfe;rewrite hf in hfe;apply CachedTwoPhaseReplay.index_injective in hfe;subst env''.
    rewrite hf in hr.
    destruct(ih(S i)env' nextPend final global hstatic hunique hr hfinal checked)as[g hfold].
    exists(Nat.max f g);cbn[SourceCheckDecl.fold].
    rewrite(SourceGeneralFuel.declaration mode f(Nat.max f g)(Nat.le_max_l f g)pins env d env' hc).
    cbn[bind ret];exact(SourceGeneralFuel.fold mode g(Nat.max f g)(Nat.le_max_r f g)ds pins env' global hfold).
Qed.
End Replay.
End CachedGeneralReplay.
Print Assumptions CachedGeneralReplay.replay.
