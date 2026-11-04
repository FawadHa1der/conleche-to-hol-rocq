(** Complete cached block pass specialized to pure operations. Exact
    indexed lookup, all positivity branches and outside seeds preserve
    both successful results and errors without functional extensionality. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  SourceIndex CachedState CachedDeclarationChecks CachedBlockOps CachedBlockInstall CachedBlockPositivity CachedBlockRecCheck
  CachedBlockTail CachedBlockDriver CachedBlockErasure CachedMappedErasure CachedFormerInstallErasure
  CachedBlockConstructorErasure CachedRecursorClassErasure CachedPositivityErasure CachedGenRecErasure CachedBlockTailErasure
  NestLookupContext NestLookupWalk NestLookupBlock.
Import ListNotations.
Unset Implicit Arguments.
Module CachedBlockPassErasure.
Import BlockInstallation BlockPositivity GeneratedRecursorCheck CachedState CachedBlockErasure CachedMappedErasure.
Module B:=InductiveBlocks.
Module P:=UniformBlockInstall.
Module K:=CachedBlockTail.
Module D:=CachedBlockDriver.
Lemma mapped_run:forall A B C D(f:A->B)(g:C->D)(x:CheckCM B)y(k:B->CheckCM D)(l:A->Result C),
  Mapped f x y->(forall a,y=ret a->Mapped g(k(f a))(l a))->Mapped g(bindC x k)(bind y l).
Proof.
  intros A B C D f g x y k l hx hk s;specialize(hx s).
  unfold erase,bindC;destruct y as[err|a];destruct(x s)as[e|[b post]];cbn[mapR bind ret fst snd]in hx|-*;try discriminate.
  - inversion hx;reflexivity.
  - inversion hx;subst b;exact(hk a eq_refl post).
Qed.
Theorem pass:forall o env p rec,Mapped CachedBlockTailErasure.index
  (D.pass(CachedGenRecErasure.shadow o)(SourceIndex.make env)p rec)(P.checkBlockPass o env p rec).
Proof.
  intros;unfold D.pass,P.checkBlockPass;cbn[CachedGenRecErasure.shadow CachedBlockRecCheck.opsAt CachedBlockRecCheck.flush].
  apply(mapped _ _ _ _ CachedFormerInstallErasure.index);[apply CachedFormerInstallErasure.installed|intros[env1[cvs p1]]].
  cbn[CachedFormerInstallErasure.index];apply before_flush.
  apply left;[apply CachedBlockConstructorErasure.block|intros[css sorts]].
  apply(mapped_run _ _ _ _(NestLookupBlock.mapContext(SourceIndex.find(SourceIndex.make env1)))).
  - unfold Mapped,CachedBlockPositivity.blockNestCtx.
    rewrite(NestLookupBlock.context(SourceIndex.find(SourceIndex.make env1))(Env_find env1)(SourceIndex.make_find env1));apply lifts.
  - intros[ctx holes]hctx;cbn[NestLookupBlock.mapContext fst snd].
    assert(hrestore:NestLookupContext.withFind ctx(Env_find env1)=ctx).
    { rewrite <-(NestLookupBlock.context_find p1 cvs(Env_find env1)ctx holes hctx);apply NestLookupBlock.restore. }
    apply left;[apply CachedRecursorClassErasure.classes|intro cls].
    apply left.
    + rewrite <-(NestLookupBlock.block o env1(SourceIndex.find(SourceIndex.make env1))(Env_find env1)(SourceIndex.make_find env1)).
      apply CachedPositivityErasure.block.
    + intros[kinds[nfs st]].
      apply left.
      * pose proof(NestLookupBlock.seeds o env1 ctx(SourceIndex.find(SourceIndex.make env1))(Env_find env1)(SourceIndex.make_find env1)holes(snd cls)st)as he.
        rewrite hrestore in he;rewrite <-he;apply CachedPositivityErasure.seeds.
      * intro final;unfold Mapped,mapR,CachedBlockTailErasure.index;cbn[bind ret];apply returns.
Qed.
Theorem check:forall o env block p,Mapped SourceIndex.make
  (D.check(CachedGenRecErasure.shadow o)(SourceIndex.make env)block p)
  (P.checkBlock o env block(B.toBlockShape p)).
Proof.
  intros;unfold D.check,P.checkBlock;cbn[CachedGenRecErasure.shadow CachedBlockRecCheck.flush].
  apply left;[apply guard|intro];apply before_flush.
  apply(mapped _ _ _ _ CachedBlockTailErasure.index);[apply pass|intro;apply CachedBlockTailErasure.tail].
Qed.
End CachedBlockPassErasure.
Print Assumptions CachedBlockPassErasure.check.
