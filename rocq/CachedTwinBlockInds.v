(** Actual former installation returns the same normalized metadata and
    an explicit shared push history, or the same error/cache behavior. *)
From ConLeche Require Import Syntax BlockParts SourceIndex SourcePushedFrom SourceBlockDeltas
 CachedBlockInstall CachedPointwise CachedRelRun CachedViewBlockOps CachedViewFormerChecks.
Unset Implicit Arguments.
Module CachedTwinBlockInds.
Definition Related a b(x y:SourceIndex.Indexed*(list ConstantVal*InductiveBlocks.BlockShape)):=
 SourcePushedFrom.Pushed a b(fst x)(fst y)/\snd x=snd y.
Theorem check p q a b shape isRec:CachedViewBlockOps.Equal p q->
 (forall n,SourceIndex.find a n=SourceIndex.find b n)->
 CachedRelRun.Rel(Related a b)(CachedBlockInstall.checkBlockInds p a shape isRec)
 (CachedBlockInstall.checkBlockInds q b shape isRec).
Proof.
 intros Ops Read;unfold CachedBlockInstall.checkBlockInds;destruct(InductiveBlocks.bs_members shape)as[|ms rest];[apply CachedRelRun.error|].
 apply CachedRelRun.bind_same;[apply CachedViewFormerChecks.block;assumption|intro].
 apply CachedRelRun.bind_same;[apply CachedViewFormerChecks.blocks;assumption|intro].
 apply CachedRelRun.bind_same;[apply CachedViewFormerChecks.agree;exact Ops|intro].
 apply CachedRelRun.pure;split;[apply SourceBlockDeltas.former_pushed|reflexivity].
Qed.
End CachedTwinBlockInds.
Print Assumptions CachedTwinBlockInds.check.
