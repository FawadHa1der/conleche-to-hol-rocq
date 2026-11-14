(** The actual block-context constructor returns equal holes and contexts
    with pointwise equal lookups, or the same precise error. *)
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity SourceNestContextTwin SourceNestContextReads
 CachedState CachedBlockPositivity CachedRelRun.
Unset Implicit Arguments.
Module CachedViewNestContext.
Import BlockInstallation BlockPositivity.
Definition Related(x y:NestCtx*list Expr):=SourceNestContextTwin.Equal(fst x)(fst y)/\snd x=snd y.
Theorem block p cvs f g:(forall n,f n=g n)->
 CachedRelRun.Rel Related(CachedBlockPositivity.blockNestCtx p cvs f)(CachedBlockPositivity.blockNestCtx p cvs g).
Proof.
 intro Read;unfold CachedBlockPositivity.blockNestCtx,blockNestCtx.
 destruct(List.hd_error cvs)as[cv|];[|apply CachedRelRun.error].
 cbn[unwrap bind ret];destruct(openPisAtFvars(InductiveBlocks.bs_nP p)(cv_type cv)0)as[pq|];[|apply CachedRelRun.error].
 cbn[unwrap bind ret].
 set(a:=mkNestCtx(InductiveBlocks.memberNames p)(InductiveBlocks.blockLps p)(InductiveBlocks.bs_nP p)
 (InductiveBlocks.nIdxs p)(fst pq)(InductiveBlocks.bs_resSort p)f).
 set(b:=mkNestCtx(InductiveBlocks.memberNames p)(InductiveBlocks.blockLps p)(InductiveBlocks.bs_nP p)
 (InductiveBlocks.nIdxs p)(fst pq)(InductiveBlocks.bs_resSort p)g).
 assert(Ctx:SourceNestContextTwin.Equal a b)by(constructor;try reflexivity;exact Read).
 rewrite(SourceNestContextReads.holes a b Ctx);destruct(nestHoles b)as[holes|];[|apply CachedRelRun.error].
 apply CachedRelRun.pure;split;[exact Ctx|reflexivity].
Qed.
End CachedViewNestContext.
Print Assumptions CachedViewNestContext.block.
