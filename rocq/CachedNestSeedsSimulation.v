(** Actual cached outside-class positivity seeds. Framed root arguments
    suffice for every stored container expansion, and all seeds combine
    into one finite pure-knot execution. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceIndex SourceScopes
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedDeclarationChecks CachedBlockQueries CachedBlockPositivity NestContainerGeometry BlockPositivityRefinement
  CachedNestPosSimulation CachedNestContainerSimulation.
Import ListNotations.
Unset Implicit Arguments.
Module CachedNestSeedsSimulation.
Import BlockInstallation BlockPositivity SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockPositivity.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel fuelSlack.
Lemma empty_stack:forall ctx ds,nestWalkStack ctx[]ds=[].
Proof. intros;unfold nestWalkStack;destruct(rootParams ctx ds);reflexivity. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(core:CachedCoreCalls.CoreFnsI)(ctx:NestCtx).
Hypothesis core_calls:CachedFramedCalls.Related mode env core.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Definition ops fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall f g,f<=g->OpsRefines(ops f)(ops g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Theorem seeds:forall keys st s finalSt out,
  Forall(fun q=>Forall(Frame(hiAt ctx 0))(keyArgs(fst q)))keys->CSOK mode env s->
  K.nestSeeds(CachedBlockQueries.operations core)(SourceIndex.make env)ctx keys st s=ret(finalSt,out)->
  CSOK mode env out/\exists fuel,nestSeeds(ops fuel)env ctx keys st=ret finalSt.
Proof.
  intro keys;induction keys as[|[key np]keys ih];intros st s finalSt out hkeys hs hr;cbn[K.nestSeeds]in hr.
  - inversion hr;subst;split;[exact hs|exists 0;reflexivity].
  - inversion hkeys as[|q qs hargs hrest];subst;cbn[fst]in hargs.
    apply bind_run in hr as[[ni ty][post[hi hr]]];apply lift_run in hi as[hi he];subst post.
    apply bind_run in hr as[[kind nextSt][post[hk hr]]];cbn[snd]in hk,hr.
    pose proof(NestContainerGeometry.instantiate env ctx scopes lookup(hiAt ctx 0)(hiAt ctx 0)key ni ty hargs hi)as hty.
    set(walkFuel:=fold_left(fun a d=>Nat.max a(whnfWalkFuel d))(keyArgs key)fuelSlack)in *.
    destruct(CachedNestContainerSimulation.key mode env core ctx
      (K.nestPos(CachedBlockQueries.operations core)(SourceIndex.make env)ctx walkFuel)(fun f=>nestPos(ops f)env ctx walkFuel)
      core_calls(CachedNestPosSimulation.walk mode env core ctx core_calls scopes lookup walkFuel)
      (fun f g h=>BlockPositivityRefinement.pos(ops f)(ops g)(ops_mono f g h)env ctx walkFuel)
      scopes lookup[]0(keyName key)(keyLevels key)(keyArgs key)np ty st s kind nextSt post
      ltac:(rewrite empty_stack;exact hargs)ltac:(rewrite empty_stack;exact hty)hs hk)as[hp[f hfu]].
    destruct(ih nextSt post finalSt out hrest hp hr)as[ho[g hgu]].
    split;[exact ho|exists(Nat.max f g)];cbn[nestSeeds];fold walkFuel;rewrite hi;cbn[bind ret fst snd].
    rewrite(BlockPositivityRefinement.key(ops f)(ops(Nat.max f g))(ops_mono f(Nat.max f g)ltac:(lia))ctx env
      (nestPos(ops f)env ctx walkFuel)(nestPos(ops(Nat.max f g))env ctx walkFuel)
      (BlockPositivityRefinement.pos(ops f)(ops(Nat.max f g))(ops_mono f(Nat.max f g)ltac:(lia))env ctx walkFuel)
      []0(keyName key)(keyLevels key)(keyArgs key)np ty st(kind,nextSt)hfu);cbn[bind ret snd].
    exact(BlockPositivityRefinement.seeds(ops g)(ops(Nat.max f g))(ops_mono g(Nat.max f g)ltac:(lia))env ctx keys nextSt finalSt hgu).
Qed.
End Simulation.
End CachedNestSeedsSimulation.
Print Assumptions CachedNestSeedsSimulation.seeds.
