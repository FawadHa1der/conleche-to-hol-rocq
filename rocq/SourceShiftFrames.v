(** Hereditary annotation bounds and leaf sets under the source fvar shift.
    These strengthen mere index bounds enough to justify every recursive
    checker query and scopeAllowed comparison in the depth bisimulation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity MajorPreparation SourceFrame SourceShift.
Import ListNotations.
Unset Implicit Arguments.
Module SourceShiftFrames.
Import BlockInstallation BlockPositivity SourceFrame SourceShift.
Fixpoint Annotations e:Prop:=match e with
  |EFVar _ ty=>bvarBound ty=0 /\Annotations ty
  |EApp a b|ELam a b|EForall a b=>Annotations a /\Annotations b
  |ELet a b c=>Annotations a /\Annotations b /\Annotations c
  |EProj _ _ e=>Annotations e|_=>True end.
Lemma annotation_leaves:forall e,Annotations e <->LeavesBounded e.
Proof.
  induction e;cbn[Annotations];unfold LeavesBounded in *;cbn[MajorPreparation.fvarLeaves];
    try solve[split;[intros _ leaf hin;contradiction|auto]].
  - split.
    + intros[hb ht]l[he|hl];[subst l;exact hb|apply IHe;assumption].
    + intro h;split;[exact(h(n,e)(or_introl eq_refl))|apply IHe;intros l hl;exact(h l(or_intror hl))].
  - rewrite IHe1,IHe2;split.
    + intros[h1 h2]l hl;apply in_app_iff in hl;destruct hl;auto.
    + intro h;split;intros l hl;apply h;apply in_app_iff;auto.
  - rewrite IHe1,IHe2;split.
    + intros[h1 h2]l hl;apply in_app_iff in hl;destruct hl;auto.
    + intro h;split;intros l hl;apply h;apply in_app_iff;auto.
  - rewrite IHe1,IHe2;split.
    + intros[h1 h2]l hl;apply in_app_iff in hl;destruct hl;auto.
    + intro h;split;intros l hl;apply h;apply in_app_iff;auto.
  - rewrite IHe1,IHe2,IHe3;split.
    + intros[h1[h2 h3]]l hl;repeat rewrite in_app_iff in hl;destruct hl as[h|[h|h]];auto.
    + intro h;repeat split;intros l hl;apply h;repeat rewrite in_app_iff;auto.
  - exact IHe.
Qed.
Lemma annotations_shift:forall e p,Annotations e ->Annotations(shift p e).
Proof.
  induction e;intros p h;cbn[Annotations shift]in *;try exact I;try tauto.
  - destruct(p<=?n);[cbn[Annotations];rewrite bound;split;[tauto|apply IHe;tauto]|exact h].
  - split;[apply IHe1|apply IHe2];tauto.
  - split;[apply IHe1|apply IHe2];tauto.
  - split;[apply IHe1|apply IHe2];tauto.
  - repeat split;[apply IHe1|apply IHe2|apply IHe3];tauto.
  - apply IHe;exact h.
Qed.
Theorem frame:forall e p d,p<=d ->Frame d e ->Frame(S d)(shift p e).
Proof.
  intros e p d hpd[hw[hb hl]];split;[unfold WScoped in *;rewrite scoped by exact hpd;exact hw|split].
  - rewrite bound;exact hb.
  - apply annotation_leaves,annotations_shift,annotation_leaves;exact hl.
Qed.
Definition leaf p(l:nat*Expr):nat*Expr:=let '(i,ty):=l in if p<=?i then(S i,shift p ty)else(i,ty).
Lemma leaf_self:forall p i ty,i<p ->leaf p(i,ty)=(i,ty).
Proof. intros;unfold leaf;assert(h:(p<=?i)=false)by(apply Nat.leb_gt;lia);rewrite h;reflexivity. Qed.
Lemma leaves_self:forall e p,WScoped p e ->map(leaf p)(MajorPreparation.fvarLeaves e)=MajorPreparation.fvarLeaves e.
Proof.
  intros e p hw;transitivity(map(fun l:nat*Expr=>l)(MajorPreparation.fvarLeaves e));[|apply map_id].
  apply map_ext_in;intros[i ty]hi;apply leaf_self;exact(proj1(leaf_scoped e p i ty hw hi)).
Qed.
Theorem leaves:forall e p d,WScoped d e ->
  MajorPreparation.fvarLeaves(shift p e)=map(leaf p)(MajorPreparation.fvarLeaves e).
Proof.
  induction e;intros p d hw;cbn[shift MajorPreparation.fvarLeaves];try reflexivity.
  - cbn[WScoped MajorPreparation.wscopedB]in hw;apply andb_true_iff in hw as[hi ht].
    destruct(p<=?n)eqn:hp;cbn[MajorPreparation.fvarLeaves map];unfold leaf at 1;rewrite hp.
    + f_equal;apply IHe with(n);exact ht.
    + f_equal;symmetry;apply leaves_self;apply Nat.leb_gt in hp;apply(wscoped_mono e n p);[lia|exact ht].
  - cbn[WScoped MajorPreparation.wscopedB]in hw;apply andb_true_iff in hw as[ha hb];rewrite map_app,IHe1 with(p:=p)(d:=d),IHe2 with(p:=p)(d:=d)by assumption;reflexivity.
  - cbn[WScoped MajorPreparation.wscopedB]in hw;apply andb_true_iff in hw as[ha hb];rewrite map_app,IHe1 with(p:=p)(d:=d),IHe2 with(p:=p)(d:=d)by assumption;reflexivity.
  - cbn[WScoped MajorPreparation.wscopedB]in hw;apply andb_true_iff in hw as[ha hb];rewrite map_app,IHe1 with(p:=p)(d:=d),IHe2 with(p:=p)(d:=d)by assumption;reflexivity.
  - cbn[WScoped MajorPreparation.wscopedB]in hw;apply andb_true_iff in hw as[hab hc];apply andb_true_iff in hab as[ha hb].
    rewrite !map_app,IHe1 with(p:=p)(d:=d),IHe2 with(p:=p)(d:=d),IHe3 with(p:=p)(d:=d)by assumption;reflexivity.
  - apply IHe with d;exact hw.
Qed.
End SourceShiftFrames.
Print Assumptions SourceShiftFrames.frame.
Print Assumptions SourceShiftFrames.leaves.
