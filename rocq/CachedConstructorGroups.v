(** Actual cached constructor groups preserve declaration order and
    combine every member's checked constructor witnesses at one fuel. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedDeclarationChecks
  CachedBlockInstall CachedBlockQueries CachedConstructorSimulation BlockStageRefinement SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedConstructorGroups.
Import BlockInstallation SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module B:=InductiveBlocks.
Module K:=CachedBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Lemma ctor_monotone:forall mode f g,f<=g->forall env0 env t lps np ni u prop large cv nf former,
  Refines(checkSumCtor(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env0 env t lps np ni u prop large cv nf former)
    (checkSumCtor(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env0 env t lps np ni u prop large cv nf former).
Proof. intros;apply BlockStageRefinement.constructor,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Lemma sum_monotone:forall mode f g,f<=g->forall env0 env t lps np ni u prop large former cs,
  Refines(checkSumCtors(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env0 env t lps np ni u prop large former cs)
    (checkSumCtors(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env0 env t lps np ni u prop large former cs).
Proof. intros;apply BlockStageRefinement.constructors,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Lemma block_monotone:forall mode f g,f<=g->forall env0 env p ms,
  Refines(checkBlockCtors(CoreReduction.checkerOps(CoreKnot.pureKnot mode f))env0 env p ms)
    (checkBlockCtors(CoreReduction.checkerOps(CoreKnot.pureKnot mode g))env0 env p ms).
Proof. intros;apply BlockStageRefinement.block,checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Section Simulation.
Variables(mode:CheckMode)(env0 env:Env)(r:CachedCoreCalls.CoreFnsI).
Hypothesis calls:CachedFramedCalls.Related mode env r.
Theorem sum:forall cs s t lps np ni u prop large former stored sorts out,
  CSOK mode env s->Frame 0(cv_type former)->
  K.checkSumCtors(CachedBlockQueries.operations r)(SourceIndex.make env0)(SourceIndex.make env)
    t lps np ni u prop large former cs s=ret((stored,sorts),out)->
  stored=cs/\CSOK mode env out/\exists fuel,
    checkSumCtors(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env0 env
      t lps np ni u prop large former cs=ret(cs,sorts).
Proof.
  intro cs;induction cs as[|[cv nf]cs ih];intros s t lps np ni u prop large former stored sorts out hs hformer hr;
    cbn[K.checkSumCtors]in hr.
  - inversion hr;subst;split;[reflexivity|split;[exact hs|exists 0;reflexivity]].
  - apply bind_run in hr as[[cv' us][post[hc hr]]];apply bind_run in hr as[[rest sortss][final[ht hr]]];inversion hr;subst stored sorts out.
    destruct(CachedConstructorSimulation.constructor mode env0 env r calls s t lps np ni u prop large cv nf former cv' us post hs hformer hc)as[he[hp[f hf]]];subst cv'.
    destruct(ih post t lps np ni u prop large former rest sortss final hp hformer ht)as[he[ho[g hg]]];subst rest.
    split;[reflexivity|split;[exact ho|exists(Nat.max f g)]];cbn[checkSumCtors].
    rewrite(ctor_monotone mode f(Nat.max f g)ltac:(lia)env0 env t lps np ni u prop large cv nf former(cv,us)hf);cbn[bind ret fst snd].
    rewrite(sum_monotone mode g(Nat.max f g)ltac:(lia)env0 env t lps np ni u prop large former cs(cs,sortss)hg);reflexivity.
Qed.
Theorem block:forall members s p stored sorts out,CSOK mode env s->
  Forall(fun q=>Frame 0(cv_type(snd q)))members->
  K.checkBlockCtors(CachedBlockQueries.operations r)(SourceIndex.make env0)(SourceIndex.make env)p members s=ret((stored,sorts),out)->
  CSOK mode env out/\exists fuel,
    checkBlockCtors(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env0 env p members=ret(stored,sorts).
Proof.
  intro members;induction members as[|[ms former]members ih];intros s p stored sorts out hs hframes hr;cbn[K.checkBlockCtors]in hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - inversion hframes as[|q qs hformer hrest];subst;cbn[snd]in hformer.
    apply bind_run in hr as[[cs us][post[hc hr]]];apply bind_run in hr as[[css uss][final[ht hr]]];inversion hr;subst stored sorts out.
    destruct(sum(B.ms_ctors ms)s(cv_name(B.ms_cvT ms))(B.blockLps p)(B.bs_nP p)(B.ms_nIdx ms)(B.bs_resSort p)(B.bs_isProp p)(B.bs_large p)former cs us post hs hformer hc)as[he[hp[f hf]]];subst cs.
    destruct(ih post p css uss final hp hrest ht)as[ho[g hg]].
    split;[exact ho|exists(Nat.max f g)];cbn[checkBlockCtors].
    rewrite(sum_monotone mode f(Nat.max f g)ltac:(lia)env0 env(cv_name(B.ms_cvT ms))(B.blockLps p)(B.bs_nP p)(B.ms_nIdx ms)(B.bs_resSort p)(B.bs_isProp p)(B.bs_large p)former(B.ms_ctors ms)(B.ms_ctors ms,us)hf);cbn[bind ret fst snd].
    rewrite(block_monotone mode g(Nat.max f g)ltac:(lia)env0 env p members(css,uss)hg);reflexivity.
Qed.
End Simulation.
End CachedConstructorGroups.
Print Assumptions CachedConstructorGroups.block.
