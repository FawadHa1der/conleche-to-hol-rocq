(** Complete actual cached block tail, including constructor insertion,
    generated-recursion overlays, stored rules and projection tables. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement SourceFrame SourceIndex
  CachedState CachedInvariant CachedExecutable CachedDeclarationChecks CachedBlockOps CachedBlockInstall
  CachedBlockRecCheck CachedBlockTail CachedBlockTailErasure CachedStoredBlockErasure CachedBlockStatic CachedBlockQueries
  CachedIndexSortSimulation CachedGeneratedStageSimulation CachedMappedEffects CachedTableEffects
  ClassOpenersFrames BlockPassFrames BlockGeneratedRefinement.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockTailSimulation.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceFrame
  CachedState CachedInvariant CachedDeclarationChecks ResultRefinement.
Module B:=InductiveBlocks.
Module K:=CachedBlockTail.
Module P:=UniformBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition ops mode fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall mode f g,f<=g->OpsRefines(ops mode f)(ops mode g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Theorem tail:forall mode cachedFuel sourceOps env0 raw rec q s block feout out,
  P.checkBlockPass sourceOps env0 raw rec=ret q->CachedBlockStatic.Holds(P.passEnv q)->CSOK mode(P.passEnv q)s->
  K.checkBlockTail mode cachedFuel block(CachedBlockTailErasure.index q)s=ret(feout,out)->
  exists fuel env,feout=SourceIndex.make env/\P.checkBlockTail(ops mode fuel)block q=ret env/\
    CSOK mode env out/\flushed out=out.
Proof.
  intros mode cachedFuel sourceOps env0 raw rec q s block feout out hpass hstatic hs hr.
  destruct(BlockPassFrames.frames _ _ _ _ _ hpass)as[hformers hopeners].
  pose proof(BlockPassFrames.constructors _ _ _ _ _ hpass hstatic)as hstatic2.
  assert(hmembers:Forall(fun v=>Frame 0(cv_type(snd v)))(combine(B.bs_members(P.passShape q))(P.passFormers q))).
  { clear -hformers;generalize(B.bs_members(P.passShape q));induction hformers;intros[|ms members];cbn[combine];try constructor;auto. }
  unfold K.checkBlockTail,CachedBlockTailErasure.index in hr;
    cbn[K.passShape K.passEnv K.passFormers K.passCtors K.passKinds K.passParams K.passTable K.passReading K.passClasses K.passSorts]in hr.
  apply bind_run in hr as[isorts[postIndex[hindex hr]]].
  destruct(CachedIndexSortSimulation.indices mode(P.passEnv q)_(CachedBlockStatic.related _ hstatic mode cachedFuel)_ s(P.passShape q)isorts postIndex hs hmembers hindex)
    as[hsIndex[fi hpindex]].
  rewrite CachedBlockInstall.constructors_make in hr.
  set(env2:=B.consBlockCtors(B.bs_nP(P.passShape q))(P.passCtors q)(P.passEnv q))in *.
  apply bind_run in hr as[[][postFlush[hflush hr]]];inversion hflush;subst postFlush.
  apply bind_run in hr as[recs[postGen[hgen hr]]].
  destruct(CachedGeneratedStageSimulation.generated mode cachedFuel env2(flushed postIndex)(P.passShape q)
    (blockNestedBit(P.passShape q)(P.passKinds q))(P.passParams q)(P.passTable q)(P.passReading q)(P.passClasses q)(P.passFormers q)block recs postGen
    hstatic2(CachedInvariant.flush mode env2 mode(P.passEnv q)postIndex hsIndex)hformers hopeners hgen)
    as[hsGen[hflushed[fg hpgen]]].
  rewrite CachedStoredBlockErasure.recursors in hr.
  destruct(CachedMappedEffects.success _ _ _ _ _(CachedTableEffects.tables(P.passShape q)
    (combine(B.bs_members(P.passShape q))(combine(P.passCtors q)(P.passSorts q)))
    (consBlockRecsT(Env_find env2)(P.passShape q)0 recs env2))postGen feout out hr)
    as[env[htables[he hout]]];subst feout out.
  exists(Nat.max fi fg),env;split;[reflexivity|split;[|split;[|exact hflushed]]].
  - unfold P.checkBlockTail,ops.
    rewrite(CachedIndexSortSimulation.monotone mode fi(Nat.max fi fg)ltac:(lia)(P.passEnv q)(P.passShape q)_ isorts hpindex);cbn[bind ret];fold env2.
    fold(ops mode(Nat.max fi fg)).
    unfold CachedGeneratedStageSimulation.ops in hpgen;fold(ops mode fg)in hpgen.
    rewrite(BlockGeneratedRefinement.generated(ops mode fg)(ops mode(Nat.max fi fg))(ops_mono mode fg(Nat.max fi fg)ltac:(lia))
      env2(P.passShape q)(blockNestedBit(P.passShape q)(P.passKinds q))(P.passParams q)(P.passTable q)(P.passReading q)(P.passClasses q)(P.passFormers q)block recs hpgen).
    exact htables.
  - rewrite <-hflushed;exact(CachedInvariant.flush mode env mode env2 postGen hsGen).
Qed.
End CachedBlockTailSimulation.
Print Assumptions CachedBlockTailSimulation.tail.
