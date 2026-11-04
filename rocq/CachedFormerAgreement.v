(** Actual cached parameter agreement derives canonical comparison frames
    from checked former outputs and combines all successful query fuels. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks
  CachedBlockInstall CachedBlockQueries CachedDomainSimulation BlockStageRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedFormerAgreement.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Lemma monotone:forall mode f g,f<=g->forall env np cv u cvs,
  Refines(checkBlockAgree(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env np cv u cvs)
    (checkBlockAgree(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env np cv u cvs).
Proof. intros;apply BlockStageRefinement.agree,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem agree:forall cvs s np cv0 u0 out,CSOK mode env s->Frame 0(cv_type cv0)->Forall(fun q=>Frame 0(cv_type(fst q)))cvs->
  K.checkBlockAgree(CachedBlockQueries.operations r)(SourceIndex.make env)np cv0 u0 cvs s=ret(tt,out)->
  CSOK mode env out/\exists fuel,checkBlockAgree(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env np cv0 u0 cvs=ret tt.
Proof.
  intro cvs;induction cvs as[|[cv u]cvs ih];intros s np cv0 u0 out hs hcv0 hcvs hr;cbn[K.checkBlockAgree]in hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - inversion hcvs as[|q qs hcv hrest];subst;cbn[fst]in hcv.
    apply bind_run in hr as[[ps body][post[hp hr]]];apply lift_run in hp as[hp he];subst post;apply unwrap_ok in hp.
    apply bind_run in hr as[[qs tail][post[hq hr]]];apply lift_run in hq as[hq he];subst post;apply unwrap_ok in hq.
    apply bind_run in hr as[[][post[hlen hr]]];apply lift_run in hlen as[hlen he];subst post;apply guard_ok in hlen as[hlen _].
    apply bind_run in hr as[[][post[hd hr]]].
    apply bind_run in hr as[ok[post'[hu hr]]];apply lift_run in hu as[hu he];subst post'.
    apply bind_run in hr as[[][post'[hok hr]]];apply lift_run in hok as[hok he];subst post';apply guard_ok in hok as[hok _];subst ok.
    cbn[fst snd]in hd,hlen.
    destruct(CachedDomainSimulation.domains mode env r calls np Invalid 0 qs(map fvarTypeD ps)s post hs
      (CachedDomainSimulation.canonical qs ps(CachedDomainSimulation.opened np(cv_type cv)qs tail hcv hq)
        (CachedDomainSimulation.opened np(cv_type cv0)ps body hcv0 hp))hd)as[hpost[f hf]].
    destruct(ih post np cv0 u0 out hpost hcv0 hrest hr)as[ho[g hg]].
    split;[exact ho|exists(Nat.max f g)];cbn[checkBlockAgree];rewrite hp,hq;cbn[unwrap bind ret fst snd];rewrite hlen;cbn[guard bind ret].
    unfold checkBlockDomsAt;rewrite(CachedDomainSimulation.monotone mode f(Nat.max f g)(Nat.le_max_l f g)env Invalid 0 qs(map fvarTypeD ps)np tt hf);cbn[bind ret].
    change(liftFueled UniverseMismatch(LevelCompare.UniverseCompare.isEquiv u u0)=ret true)in hu;rewrite hu;cbn[bind ret guard].
    exact(monotone mode g(Nat.max f g)(Nat.le_max_r f g)env np cv0 u0 cvs tt hg).
Qed.
End Simulation.
End CachedFormerAgreement.
Print Assumptions CachedFormerAgreement.agree.
