(** Missing annotated free-variable slots are preserved by successful
    depth-equivariant source operations. This is a syntactic corollary of
    the proved shift law and frame preservation, independent of model or
    semantic soundness. It permits candidate-independence proofs for fields
    of nonrecursive inductives without circular checker assumptions. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity MajorPreparation SourceFrame
  SourceShift SourceShiftFrames SourceShiftCalls.
Import ListNotations.
Unset Implicit Arguments.
Module HoleGapPreservation.
Import BlockInstallation BlockPositivity SourceFrame SourceShift SourceShiftFrames SourceShiftCalls.
Definition Gap p e:=forall i ty,In(i,ty)(MajorPreparation.fvarLeaves e)->i<>p.
Lemma gap_left:forall p a b,Gap p(EApp a b)->Gap p a.
Proof. intros p a b h i ty hi;apply(h i ty);cbn[MajorPreparation.fvarLeaves];apply in_or_app;left;exact hi. Qed.
Lemma gap_right:forall p a b,Gap p(EApp a b)->Gap p b.
Proof. intros p a b h i ty hi;apply(h i ty);cbn[MajorPreparation.fvarLeaves];apply in_or_app;right;exact hi. Qed.
Theorem inverse_gap:forall e p,Gap p e->shift p(unshift p e)=e.
Proof.
  induction e;intros p hg;cbn[shift unshift];try reflexivity.
  - assert(hne:n<>p)by(apply(hg n e);left;reflexivity).
    destruct(p <? n)eqn:hn;cbn[shift].
    + apply Nat.ltb_lt in hn;assert(hp:(p<=?Nat.pred n)=true)by(apply Nat.leb_le;lia);rewrite hp.
      rewrite IHe by(intros i ty hi;apply(hg i ty);right;exact hi);rewrite Nat.succ_pred_pos by lia;reflexivity.
    + apply Nat.ltb_ge in hn;assert(hp:(p<=?n)=false)by(apply Nat.leb_gt;lia);rewrite hp;reflexivity.
  - rewrite IHe1,IHe2;[reflexivity|exact(gap_right _ _ _ hg)|exact(gap_left _ _ _ hg)].
  - rewrite IHe1,IHe2;[reflexivity|exact(gap_right _ _ _ hg)|exact(gap_left _ _ _ hg)].
  - rewrite IHe1,IHe2;[reflexivity|exact(gap_right _ _ _ hg)|exact(gap_left _ _ _ hg)].
  - rewrite IHe1,IHe2,IHe3;[reflexivity| | |];intros i ty hi;apply(hg i ty);cbn[MajorPreparation.fvarLeaves];repeat rewrite in_app_iff;auto.
  - rewrite IHe;[reflexivity|exact hg].
Qed.
Lemma annotations_reflect:forall e p,Annotations(shift p e)->Annotations e.
Proof.
  induction e;intros p ha;cbn[shift Annotations]in *;try exact I.
  - destruct(p<=?n);[cbn[Annotations]in ha;rewrite SourceShift.bound in ha;split;[tauto|apply IHe with p;tauto]|exact ha].
  - split;[apply IHe1 with p|apply IHe2 with p];tauto.
  - split;[apply IHe1 with p|apply IHe2 with p];tauto.
  - split;[apply IHe1 with p|apply IHe2 with p];tauto.
  - repeat split;[apply IHe1 with p|apply IHe2 with p|apply IHe3 with p];tauto.
  - apply IHe with p;exact ha.
Qed.
Theorem frame_reflect:forall e p d,p<=d->Frame(S d)(shift p e)->Frame d e.
Proof.
  intros e p d hp[hw[hb ha]];split;[unfold WScoped in *;rewrite SourceShift.scoped in hw by exact hp;exact hw|split].
  - rewrite SourceShift.bound in hb;exact hb.
  - apply annotation_leaves,annotations_reflect with p,annotation_leaves;exact ha.
Qed.
Theorem unshift_frame:forall e p d,p<=d->Gap p e->Frame(S d)e->Frame d(unshift p e).
Proof. intros;eapply frame_reflect;[exact H|rewrite inverse_gap by exact H0;exact H1]. Qed.
Theorem shifted_gap:forall e p d,WScoped d e->Gap p(shift p e).
Proof.
  intros e p d hw i ty hi;rewrite(SourceShiftFrames.leaves e p d hw)in hi.
  apply in_map_iff in hi as[[j t][he hin]];unfold leaf in he;destruct(p<=?j)eqn:hj;inversion he;subst i ty;
    [apply Nat.leb_le in hj|apply Nat.leb_gt in hj];lia.
Qed.
Theorem unary:forall f,UnaryShift f->UnaryFrames f->forall p d e v,p<=d->Gap p e->Frame(S d)e->
  f(S d)e=ret v->Gap p v.
Proof.
  intros f hs hf p d e v hp hg he hr.
  pose proof(unshift_frame e p d hp hg he)as hdown.
  rewrite <-(inverse_gap e p hg)in hr;rewrite(hs p d(unshift p e)hp hdown)in hr.
  destruct(f d(unshift p e))as[err|z]eqn:hz;try discriminate;inversion hr;subst v.
  apply shifted_gap with d;exact(proj1(hf _ _ _ hdown hz)).
Qed.
End HoleGapPreservation.
Print Assumptions HoleGapPreservation.unary.
