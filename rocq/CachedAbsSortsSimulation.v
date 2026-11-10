(** Actual absolute constructor-field sorts consume the frames produced
    by positivity normalization, including every canonical opened field. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity SourceFrame SourceIndex
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedDeclarationChecks CachedBlockQueries CachedBlockPositivity CachedFieldFrames CachedFieldSortSimulation BlockPositivityRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module CachedAbsSortsSimulation.
Import BlockInstallation BlockPositivity SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockPositivity.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(core:CachedCoreCalls.CoreFnsI)(ctx:NestCtx).
Hypothesis core_calls:CachedFramedCalls.Related mode env core.
Definition ops fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall f g,f<=g->OpsRefines(ops f)(ops g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Theorem sorts:forall cs os s out,Forall(fun o=>Frame(hiAt ctx 0)(snd o))os->CSOK mode env s->
  K.checkAbsCtorSorts(CachedBlockQueries.operations core)(SourceIndex.make env)ctx cs os s=ret(tt,out)->
  CSOK mode env out/\exists fuel,checkAbsCtorSorts(ops fuel)env ctx cs os=ret tt.
Proof.
  intro cs;induction cs as[|[cv nf]cs ih];intros[|[ks e]os]s out hf hs hr;cbn[K.checkAbsCtorSorts]in hr;
    try(solve[inversion hr;subst;split;[exact hs|exists 0;reflexivity]]).
  inversion hf as[|x xs he hrest];subst;cbn[snd]in he.
  apply bind_run in hr as[[][post[hl hr]]];apply lift_run in hl as[hl hp];subst post.
  apply bind_run in hr as[[fvs tail][post[ho hr]]];apply lift_run in ho as[ho hp];subst post;apply unwrap_ok in ho.
  apply bind_run in hr as[us[post[hfields hr]]];cbn[fst snd]in hl,ho,hfields.
  pose proof(proj1(CachedFieldFrames.opened nf(hiAt ctx 0)e fvs tail he ho))as hfs.
  destruct(CachedFieldSortSimulation.fields mode env core core_calls nf s(InductiveBlocks.levelIsProp(ctxSort ctx))false(ctxSort ctx)
    (hiAt ctx 0)fvs[]us post hs hfs hfields)as[hp[f hfu]].
  destruct(ih os post out hrest hp hr)as[hout[g hgu]].
  split;[exact hout|exists(Nat.max f g)];cbn[checkAbsCtorSorts fst snd].
  rewrite hl;cbn[bind ret];rewrite ho;cbn[unwrap bind ret fst snd].
  pose proof(CachedFieldSortSimulation.monotone mode f(Nat.max f g)ltac:(lia)env(InductiveBlocks.levelIsProp(ctxSort ctx))false(ctxSort ctx)
    (hiAt ctx 0)fvs[]nf us hfu)as hfieldsPure;fold(ops(Nat.max f g))in hfieldsPure;rewrite hfieldsPure;cbn[bind ret].
  rewrite(BlockPositivityRefinement.sorts(ops g)(ops(Nat.max f g))(ops_mono g(Nat.max f g)ltac:(lia))env ctx cs os tt hgu);reflexivity.
Qed.
Theorem all:forall css oss s out,Forall(Forall(fun o=>Frame(hiAt ctx 0)(snd o)))oss->CSOK mode env s->
  K.checkAbsCtorSortsAll(CachedBlockQueries.operations core)(SourceIndex.make env)ctx css oss s=ret(tt,out)->
  CSOK mode env out/\exists fuel,checkAbsCtorSortsAll(ops fuel)env ctx css oss=ret tt.
Proof.
  intro css;induction css as[|cs css ih];intros[|os oss]s out hf hs hr;cbn[K.checkAbsCtorSortsAll]in hr;
    try(solve[inversion hr;subst;split;[exact hs|exists 0;reflexivity]]).
  inversion hf as[|x xs he hrest];subst.
  apply bind_run in hr as[[][post[hfirst hr]]].
  destruct(sorts cs os s post he hs hfirst)as[hp[f hfu]].
  destruct(ih oss post out hrest hp hr)as[hout[g hgu]].
  split;[exact hout|exists(Nat.max f g)];cbn[checkAbsCtorSortsAll].
  rewrite(BlockPositivityRefinement.sorts(ops f)(ops(Nat.max f g))(ops_mono f(Nat.max f g)ltac:(lia))env ctx cs os tt hfu);cbn[bind ret].
  exact(BlockPositivityRefinement.all_sorts(ops g)(ops(Nat.max f g))(ops_mono g(Nat.max f g)ltac:(lia))env ctx css oss tt hgu).
Qed.
End Simulation.
End CachedAbsSortsSimulation.
Print Assumptions CachedAbsSortsSimulation.all.
