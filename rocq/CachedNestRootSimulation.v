(** Root constructor traversal for the actual cached positivity checker.
    The recursive walk is now concrete, and every returned normal telescope
    has the frame used by the subsequent absolute field-sort checks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceIndex SourceScopes
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedDeclarationChecks CachedBlockQueries CachedBlockPositivity NestStoredConstructors BlockPositivityRefinement
  CachedNestConstructorsSimulation CachedNestPosSimulation.
Import ListNotations.
Unset Implicit Arguments.
Module CachedNestRootSimulation.
Import BlockInstallation BlockPositivity SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockPositivity.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(core:CachedCoreCalls.CoreFnsI)(ctx:NestCtx).
Hypothesis core_calls:CachedFramedCalls.Related mode env core.
Hypothesis scopes:SourceScopes.Scoped env.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Definition ops fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall f g,f<=g->OpsRefines(ops f)(ops g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Theorem root:forall css holes st s oss finalSt out,
  Forall(Forall(fun c=>NestStoredConstructors.Closed(fst c)))css->
  length(ctxNames ctx)=length holes->Forall(Frame(hiAt ctx 0))(ctxParams ctx++holes)->CSOK mode env s->
  K.nestRoot(CachedBlockQueries.operations core)(SourceIndex.make env)ctx holes css st s=ret((oss,finalSt),out)->
  CSOK mode env out/\Forall(Forall(fun o=>Frame(hiAt ctx 0)(snd o)))oss/\exists fuel,
  nestRoot(ops fuel)env ctx holes css st=ret(oss,finalSt).
Proof.
  intro css;induction css as[|cs css ih];intros holes st s oss finalSt out hc hlen hf hs hr;cbn[K.nestRoot]in hr.
  - inversion hr;subst;split;[exact hs|split;[constructor|exists 0;reflexivity]].
  - inversion hc as[|x xs hcs hrest];subst.
    apply bind_run in hr as[[os nextSt][post[hctors hr]]];apply bind_run in hr as[[restOs restSt][final[hroot hr]]];inversion hr;subst oss finalSt out.
    destruct(CachedNestConstructorsSimulation.constructors mode env core ctx
      (fun crest=>K.nestPos(CachedBlockQueries.operations core)(SourceIndex.make env)ctx(whnfWalkFuel crest))
      (fun f crest=>nestPos(ops f)env ctx(whnfWalkFuel crest))core_calls
      (fun crest=>CachedNestPosSimulation.walk mode env core ctx core_calls scopes lookup(whnfWalkFuel crest))
      (fun f g h crest=>BlockPositivityRefinement.pos(ops f)(ops g)(ops_mono f g h)env ctx(whnfWalkFuel crest))
      cs[](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes st s os nextSt post hcs hlen hf hs hctors)
      as[hp[hn[f hfu]]].
    cbn[snd]in hroot.
    destruct(ih holes nextSt post restOs restSt final hrest hlen hf hp hroot)as[ho[hnrest[g hgu]]].
    split;[exact ho|split;[constructor;assumption|exists(Nat.max f g)]];cbn[nestRoot].
    rewrite(BlockPositivityRefinement.ctors(ops f)(ops(Nat.max f g))(ops_mono f(Nat.max f g)ltac:(lia))ctx env
      (fun crest=>nestPos(ops f)env ctx(whnfWalkFuel crest))(fun crest=>nestPos(ops(Nat.max f g))env ctx(whnfWalkFuel crest))
      (fun crest=>BlockPositivityRefinement.pos(ops f)(ops(Nat.max f g))(ops_mono f(Nat.max f g)ltac:(lia))env ctx(whnfWalkFuel crest))
      [](hiAt ctx 0)(map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs st(os,nextSt)hfu);cbn[bind ret fst snd].
    rewrite(BlockPositivityRefinement.root(ops g)(ops(Nat.max f g))(ops_mono g(Nat.max f g)ltac:(lia))env ctx holes css nextSt(restOs,restSt)hgu);reflexivity.
Qed.
End Simulation.
End CachedNestRootSimulation.
Print Assumptions CachedNestRootSimulation.root.
