(** Complete actual cached block positivity: context, uniformity, recursive
    nested traversal and absolute field universes replay at finite fuel.
    All input frames follow from checked syntax and stored source scopes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity SourceFrame SourceIndex SourceScopes
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement CachedState CachedInvariant CachedCoreCalls CachedFramedCalls
  CachedDeclarationChecks CachedBlockQueries CachedBlockPositivity NestStoredConstructors NestRootFrames NestLookupBlock
  BlockPositivityRefinement CachedNestRootSimulation CachedAbsSortsSimulation.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockPositivitySimulation.
Import BlockInstallation BlockPositivity SourceFrame CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module K:=CachedBlockPositivity.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(core:CachedCoreCalls.CoreFnsI).
Hypothesis core_calls:CachedFramedCalls.Related mode env core.
Hypothesis scopes:SourceScopes.Scoped env.
Definition ops fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall f g,f<=g->OpsRefines(ops f)(ops g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Theorem block:forall find p cvs css s value out,(forall n,find n=Env_find env n)->
  Forall NestStoredConstructors.Closed cvs->Forall(Forall(fun c=>NestStoredConstructors.Closed(fst c)))css->CSOK mode env s->
  K.checkBlockPositivity(CachedBlockQueries.operations core)(SourceIndex.make env)find p cvs css s=ret(value,out)->
  CSOK mode env out/\exists fuel,checkBlockPositivity(ops fuel)env(Env_find env)p cvs css=ret value.
Proof.
  intros find p cvs css s value out lookup hc hcs hs hr;unfold K.checkBlockPositivity in hr.
  apply bind_run in hr as[[ctx holes][post[hctx hr]]];apply lift_run in hctx as[hctx he];subst post.
  apply bind_run in hr as[[][post[hu hr]]];apply lift_run in hu as[hu he];subst post.
  apply bind_run in hr as[[oss st][post[hroot hr]]].
  apply bind_run in hr as[[][final[hsorts hr]]];inversion hr;subst value out;cbn[fst snd]in hsorts.
  destruct(NestRootFrames.context env find p cvs ctx holes scopes lookup hc hctx)as[hlookup[hlen himages]].
  destruct(CachedNestRootSimulation.root mode env core ctx core_calls scopes hlookup css holes emptyState s oss st post hcs hlen himages hs hroot)
    as[hp[hframes[f hfu]]].
  destruct(CachedAbsSortsSimulation.all mode env core ctx core_calls css oss post final hframes hp hsorts)as[ho[g hgu]].
  split;[exact ho|exists(Nat.max f g)].
  rewrite <-(NestLookupBlock.block(ops(Nat.max f g))env find(Env_find env)lookup p cvs css).
  unfold checkBlockPositivity;rewrite hctx;cbn[bind ret];rewrite hu;cbn[bind ret].
  pose proof(BlockPositivityRefinement.root(ops f)(ops(Nat.max f g))(ops_mono f(Nat.max f g)ltac:(lia))env ctx holes css emptyState(oss,st)hfu)as hrootPure.
  rewrite hrootPure;cbn[bind ret fst snd].
  rewrite(BlockPositivityRefinement.all_sorts(ops g)(ops(Nat.max f g))(ops_mono g(Nat.max f g)ltac:(lia))env ctx css oss tt hgu);reflexivity.
Qed.
End Simulation.
End CachedBlockPositivitySimulation.
Print Assumptions CachedBlockPositivitySimulation.block.
