(** The complete indexed former installation preserves the pure
    result through the exact FEnv representation map. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall SourceIndex CachedState CachedBlockOps CachedBlockInstall
  CachedBlockErasure CachedBlockFormerErasure CachedMappedErasure.
Import ListNotations.
Unset Implicit Arguments.
Module CachedFormerInstallErasure.
Import BlockInstallation CachedState CachedBlockErasure CachedMappedErasure.
Module B:=InductiveBlocks.
Module K:=CachedBlockInstall.
Definition index(q:Env*(list ConstantVal*B.BlockShape)):=let '(env,out):=q in(SourceIndex.make env,out).
Theorem installed:forall o env p rec,
  Mapped index(K.checkBlockInds(ops o)(SourceIndex.make env)p rec)(checkBlockInds o env p rec).
Proof.
  intros;unfold K.checkBlockInds,checkBlockInds;destruct(B.bs_members p)as[|ms rest].
  - apply fail.
  - apply left;[apply CachedBlockFormerErasure.tele|intro q].
    apply left;[apply CachedBlockFormerErasure.teles|intro qs].
    apply left;[apply CachedBlockFormerErasure.agree|intro].
    unfold Mapped,mapR,index;cbn[bind ret];rewrite K.formers_make;apply returns.
Qed.
End CachedFormerInstallErasure.
Print Assumptions CachedFormerInstallErasure.installed.
