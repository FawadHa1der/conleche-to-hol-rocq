(** Projection-type syntax follows the actual table lookup, level/arity
    guards and bulk substitution. The returned type has no annotation
    leaves beyond those of the projected term and its inferred type. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity MajorPreparation CoreInference ListInstantiation BulkFold
  SourceFrame SourceConstants SourceSpines SourceProjectionFrames CachedStoredFrames.
Import ListNotations.
Unset Implicit Arguments.
Module SourceProjectionSyntax.
Import BlockInstallation BlockPositivity MajorPreparation SourceFrame.
Lemma bulk_leaves:forall vs e k leaf,In leaf(fvarLeaves(ListInstantiation.instantiateList e vs k))->
  In leaf(fvarLeaves e)\/exists v,In v vs/\In leaf(fvarLeaves v).
Proof.
  induction vs;intros e k leaf hl;[left;exact hl|].
  rewrite BulkFold.cons in hl;apply instantiate_leaves in hl as[hl|hl].
  - destruct(IHvs _ _ _ hl)as[he|[v[hv hlv]]];[left;exact he|right;exists v;split;[right;exact hv|exact hlv]].
  - right;exists a;split;[left;reflexivity|exact hl].
Qed.
Theorem run:forall env sn i e te T,CoreInference.inferProjection env sn i e te=ret T->
  exists us entry,getAppFn te=EConst sn us/\Env_findProj env sn i=Some entry/\
    length(getAppArgs te)=pe_numParams entry/\length us=length(pe_levelParams entry)/\
    MajorPreparation.entryFireOk entry us=true/\T=CoreInference.typeAt entry us(getAppArgs te)e.
Proof.
  intros env sn i e te T hr;unfold CoreInference.inferProjection in hr;destruct(getAppFn te)eqn:hh;try discriminate.
  destruct(Env_findProj env n i)as[entry|]eqn:he;[|discriminate].
  destruct(Name_eqb n sn&&(length(getAppArgs te)=?pe_numParams entry)&&(length l=?length(pe_levelParams entry)))eqn:hg;[|discriminate].
  apply bind_ok in hr as[[][hfire hr]];apply guard_ok in hfire as[hfire _];inversion hr;subst T.
  repeat rewrite andb_true_iff in hg;destruct hg as[[hn hp]hu];apply Name_eqb_eq in hn;subst n;
    apply Nat.eqb_eq in hp,hu;exists l,entry;repeat split;assumption||reflexivity.
Qed.
Theorem leaves:forall env,SourceProjectionFrames.Scoped env->forall sn i e te T,
  CoreInference.inferProjection env sn i e te=ret T->LeavesSub te e->LeavesSub T e.
Proof.
  intros env hs sn i e te T hr hsub;destruct(run _ _ _ _ _ _ hr)as[us[entry[hh[he[hp[hu[hfire ->]]]]]]].
  intros leaf hl;unfold CoreInference.typeAt in hl;apply bulk_leaves in hl as[hl|[v[hv hl]]].
  - destruct(hs sn i entry he)as[hfree hbound].
    rewrite(SourceConstants.closed_leaves _ ltac:(rewrite CachedStoredFrames.levels_fvar;exact hfree))in hl;contradiction.
  - destruct hv as[<-|hv];[exact hl|].
    apply in_rev in hv;apply hsub;rewrite <-(mkAppN_getApp te);apply SourceSpines.leaves;right;exists v;split;assumption.
Qed.
Theorem frames:forall env,SourceProjectionFrames.Scoped env->forall d sn i e te T,
  Frame d e->Frame d te->LeavesSub te e->CoreInference.inferProjection env sn i e te=ret T->Frame d T/\LeavesSub T e.
Proof.
  intros env hs d sn i e te T he ht hl hr;split.
  - exact(SourceProjectionFrames.projection env hs d sn i e te T he ht hr).
  - exact(leaves env hs sn i e te T hr hl).
Qed.
End SourceProjectionSyntax.
Print Assumptions SourceProjectionSyntax.frames.
