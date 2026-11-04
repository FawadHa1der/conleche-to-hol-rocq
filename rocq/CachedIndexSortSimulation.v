(** Actual cached index-binder sort checks use the frames obtained by
    opening each checked former and skipping its canonical parameters. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks CachedBlockInstall
  CachedBlockQueries CachedFieldFrames CachedFieldSortSimulation BlockStageRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedIndexSortSimulation.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module B:=InductiveBlocks.
Module K:=CachedBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Lemma monotone:forall mode f g,f<=g->forall env p ms,
  Refines(checkBlockIdxSorts(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env p ms)
    (checkBlockIdxSorts(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env p ms).
Proof. intros;apply BlockStageRefinement.indices,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem indices:forall members s p sorts out,CSOK mode env s->Forall(fun q=>Frame 0(cv_type(snd q)))members->
  K.checkBlockIdxSorts(CachedBlockQueries.operations r)(SourceIndex.make env)p members s=ret(sorts,out)->
  CSOK mode env out/\exists fuel,checkBlockIdxSorts(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env p members=ret sorts.
Proof.
  intro members;induction members as[|[ms cv]members ih];intros s p sorts out hs hframes hr;cbn[K.checkBlockIdxSorts]in hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - inversion hframes as[|q qs hcv hrest];subst;cbn[snd]in hcv.
    apply bind_run in hr as[[fvs tail][post[ho hr]]];apply lift_run in ho as[ho he];subst post;apply unwrap_ok in ho.
    apply bind_run in hr as[us[post[hsort hr]]];apply bind_run in hr as[rest[final[ht hr]]];inversion hr;subst sorts out.
    pose proof(proj1(CachedFieldFrames.opened(B.bs_nP p+B.ms_nIdx ms)0(cv_type cv)fvs tail hcv ho))as hf.
    pose proof(CachedFieldFrames.skip 0(B.bs_nP p)fvs hf)as hfields;cbn[Nat.add]in hfields.
    cbn[fst snd]in hsort.
    destruct(CachedFieldSortSimulation.fields mode env r calls(B.ms_nIdx ms)s true false(B.bs_resSort p)(B.bs_nP p)(skipn(B.bs_nP p)fvs)[]us post hs hfields hsort)as[hp[f hfu]].
    destruct(ih post p rest final hp hrest ht)as[hfinal[g hg]].
    split;[exact hfinal|exists(Nat.max f g)];cbn[checkBlockIdxSorts];rewrite ho;cbn[unwrap bind ret fst snd].
    rewrite(CachedFieldSortSimulation.monotone mode f(Nat.max f g)ltac:(lia)env true false(B.bs_resSort p)(B.bs_nP p)(skipn(B.bs_nP p)fvs)[](B.ms_nIdx ms)us hfu);cbn[bind ret].
    rewrite(monotone mode g(Nat.max f g)ltac:(lia)env p members rest hg);reflexivity.
Qed.
End Simulation.
End CachedIndexSortSimulation.
Print Assumptions CachedIndexSortSimulation.indices.
