(** Complete actual memoized/indexed general-block checker simulation.
    Every successful execution yields one finite pure source run, the exact
    indexed output and all backing needed to continue checking declarations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockTail CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement
  SourceIndex CachedState CachedInvariant CachedBlockTail CachedBlockTailErasure CachedBlockStatic CachedBlockPassSimulation
  CachedBlockTailSimulation BlockDriverRefinement BlockStaticClosure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockSimulation.
Import BlockInstallation CachedState CachedInvariant ResultRefinement.
Module B:=InductiveBlocks.
Module K:=CachedBlockTail.
Module P:=UniformBlockInstall.
Local Opaque CoreReduction.whnfLoopFuel CoreReduction.whnfCoreLoopFuel CoreKnot.checkFuel.
Definition ops mode fuel:=CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel).
Lemma ops_mono:forall mode f g,f<=g->OpsRefines(ops mode f)(ops mode g).
Proof. intros;apply checker_refines,CoreFuelMonotonicity.all_slots;assumption. Qed.
Theorem check:forall mode cachedFuel env s block parts feout out,CachedBlockStatic.Holds env->CSOK mode env s->
  K.checkBlock mode cachedFuel(SourceIndex.make env)block parts s=ret(feout,out)->
  exists fuel next,feout=SourceIndex.make next/\P.checkBlock(ops mode fuel)env block(B.toBlockShape parts)=ret next/\
    CachedBlockStatic.Holds next/\CSOK mode next out/\flushed out=out.
Proof.
  intros mode cachedFuel env s block parts feout out hs hc hr.
  destruct(K.run _ _ _ _ _ _ _ _ hr)as[hcn[hmn[q[post[hp ht]]]]].
  destruct(CachedBlockPassSimulation.pass _ _ _ _ _ _ _ _ hs(CachedInvariant.flush mode env mode env s hc)hp)
    as[fp[pure[he[hpass[hstatic hcache]]]]];subst q.
  destruct(CachedBlockTailSimulation.tail _ _ _ _ _ _ _ _ _ _ _ hpass hstatic hcache ht)
    as[ft[next[hindex[htail[hcfinal hf]]]]].
  unfold CachedBlockPassSimulation.ops in hpass;fold(ops mode fp)in hpass.
  unfold CachedBlockTailSimulation.ops in htail;fold(ops mode ft)in htail.
  set(fuel:=Nat.max fp ft).
  pose proof(BlockDriverRefinement.pass(ops mode fp)(ops mode fuel)(ops_mono mode fp fuel ltac:(unfold fuel;lia))
    env(B.toBlockShape parts)(B.blockRawRec(B.toBlockShape parts))pure hpass)as hpass'.
  pose proof(BlockDriverRefinement.tail(ops mode ft)(ops mode fuel)(ops_mono mode ft fuel ltac:(unfold fuel;lia))block pure next htail)as htail'.
  exists fuel,next;split;[exact hindex|split].
  - unfold P.checkBlock;rewrite hcn,hmn;cbn[andb guard bind ret];rewrite hpass';exact htail'.
  - split;[exact(BlockStaticClosure.tail _ _ _ _ _ _ _ hpass' hstatic htail')|split;assumption].
Qed.
End CachedBlockSimulation.
Print Assumptions CachedBlockSimulation.check.
