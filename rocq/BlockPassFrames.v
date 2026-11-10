(** Unrestricted successful block passes supply the syntax frames and
    constructor environment backing required by the actual cached tail. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail
  SourceFrame SourceConstants BlockCheckedFrames BlockParameterFrames ClassOpenersFrames CachedBlockStatic CachedConstructorStatic.
Import ListNotations.
Unset Implicit Arguments.
Module BlockPassFrames.
Import BlockInstallation BlockPositivity SourceFrame.
Module B:=InductiveBlocks.
Module P:=UniformBlockInstall.
Theorem frames:forall ops env raw rec q,P.checkBlockPass ops env raw rec=ret q->
  Forall(fun cv=>Frame 0(cv_type cv))(P.passFormers q)/\Forall ClassOpenersFrames.Opened(P.passClasses q).
Proof.
  intros ops env raw rec q hr;unfold P.checkBlockPass in hr.
  apply bind_ok in hr as[[env1[cvs p]][hi hr]];apply bind_ok in hr as[[css sorts][hc hr]].
  apply bind_ok in hr as[[ctx holes][hctx hr]];apply bind_ok in hr as[[rd ms][hclasses hr]].
  apply bind_ok in hr as[[kinds[nfs st]][hp hr]];apply bind_ok in hr as[final[hs hr]].
  inversion hr;subst q;cbn[P.passFormers P.passClasses fst snd].
  pose proof(BlockCheckedFrames.formers _ _ _ _ _ _ _ hi)as hclosed.
  split.
  - eapply Forall_impl;[|exact hclosed];intros cv[hf hb];apply SourceConstants.closed_frame;assumption.
  - destruct(BlockParameterFrames.parameters p cvs(Env_find env1)ctx holes hclosed hctx)as[hparams hlen].
    eapply ClassOpenersFrames.classes;[rewrite hlen;exact hparams|exact hclasses].
Qed.
Theorem constructors:forall ops env raw rec q,P.checkBlockPass ops env raw rec=ret q->
  CachedBlockStatic.Holds(P.passEnv q)->
  CachedBlockStatic.Holds(B.consBlockCtors(B.bs_nP(P.passShape q))(P.passCtors q)(P.passEnv q)).
Proof.
  intros ops env raw rec q hr;unfold P.checkBlockPass in hr.
  apply bind_ok in hr as[[env1[cvs p]][hi hr]];apply bind_ok in hr as[[css sorts][hc hr]].
  apply bind_ok in hr as[[ctx holes][hctx hr]];apply bind_ok in hr as[[rd ms][hclasses hr]].
  apply bind_ok in hr as[[kinds[nfs st]][hp hr]];apply bind_ok in hr as[final[hs hr]].
  inversion hr;subst q;cbn[P.passEnv P.passShape P.passCtors fst snd];intro hstatic.
  eapply CachedConstructorStatic.holds;[exact hstatic|exact hc].
Qed.
End BlockPassFrames.
Print Assumptions BlockPassFrames.frames.
Print Assumptions BlockPassFrames.constructors.
