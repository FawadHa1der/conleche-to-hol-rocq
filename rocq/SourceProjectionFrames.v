(** Projection inference frames follow from the exact lookup body scopes
    and source bulk-instantiation order, including the projected term. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity MajorPreparation CoreInference SourceFrame SourceConstants SourceShiftLists
  SourceBulkFrames CachedStoredFrames.
Unset Implicit Arguments.
Module SourceProjectionFrames.
Import BlockInstallation BlockPositivity SourceFrame.
Definition Scoped env:=forall n i entry,Env_findProj env n i=Some entry ->
  hasFvar(pe_body entry)=false /\bvarBound(pe_body entry)<=pe_numParams entry+1.
Theorem projection:forall env,Scoped env ->forall d sn i e te T,Frame d e ->Frame d te ->
  CoreInference.inferProjection env sn i e te=ret T ->Frame d T.
Proof.
  intros env scoped d sn i e te T he ht hr;unfold CoreInference.inferProjection in hr;destruct(getAppFn te);try discriminate.
  destruct(Env_findProj env n i)as[entry|]eqn:hentry;[|discriminate].
  destruct(Name_eqb n sn&&(length(getAppArgs te)=?pe_numParams entry)&&(length l=?length(pe_levelParams entry)))eqn:hguard;[|discriminate].
  apply bind_ok in hr as[u[hu hr]];inversion hr;subst T;unfold CoreInference.typeAt.
  destruct(scoped n i entry hentry)as[hf hb].
  apply andb_true_iff in hguard as[hg _];apply andb_true_iff in hg as[_ hlen];apply Nat.eqb_eq in hlen.
  apply SourceBulkFrames.frame.
  - constructor;[exact he|apply Forall_rev,SourceShiftLists.args_frame;exact ht].
  - apply SourceConstants.closed_scoped;rewrite CachedStoredFrames.levels_fvar;exact hf.
  - intros leaf hl;rewrite(SourceConstants.closed_leaves _ ltac:(rewrite CachedStoredFrames.levels_fvar;exact hf))in hl;contradiction.
  - cbn[length];rewrite length_rev,hlen,CachedStoredFrames.levels_bound;lia.
Qed.
End SourceProjectionFrames.
Print Assumptions SourceProjectionFrames.projection.
