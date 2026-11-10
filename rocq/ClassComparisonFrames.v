(** Query frames for class comparisons are derived from their actual
    range guards, canonical parameters and checked former types. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck MajorPreparation
  SourceFrame HoleBindingSyntax NestCrestFrames CrestBindingSyntax SourceConstants.
Import ListNotations.
Unset Implicit Arguments.
Module ClassComparisonFrames.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck MajorPreparation SourceFrame.
Lemma nth_frame:forall xs n d def,Forall(Frame d)xs->Frame d def->Frame d(nth n xs def).
Proof. intro xs;induction xs;intros[|n]d def hs hd;cbn[nth];try exact hd;inversion hs;subst;auto. Qed.
Lemma constant:forall names us holes d n ls,Forall(Frame d)holes->
  Frame d(targetAbs names us holes(EConst n ls)).
Proof.
  intros;assert(hc:Frame d(EConst n ls))by(split;[reflexivity|split;[reflexivity|intros leaf hl;contradiction]]).
  cbn[targetAbs];destruct(InductiveBlocks.levelListEq ls us);[destruct(InductiveBlocks.findNameIdx names n)|];try exact hc.
  apply nth_frame;assumption.
Qed.
Lemma abstract_scope:forall e names us holes d,Forall(Frame d)holes->WScoped d e->WScoped d(targetAbs names us holes e).
Proof.
  induction e;intros names us holes d hh hw;cbn[targetAbs];try exact hw.
  - exact(proj1(constant names us holes d n l hh)).
  - apply andb_true_iff in hw as[ha hb];apply andb_true_iff;split;[apply IHe1|apply IHe2];assumption.
  - apply andb_true_iff in hw as[ha hb];apply andb_true_iff;split;[apply IHe1|apply IHe2];assumption.
  - apply andb_true_iff in hw as[ha hb];apply andb_true_iff;split;[apply IHe1|apply IHe2];assumption.
  - apply andb_true_iff in hw as[hab hc];apply andb_true_iff in hab as[ha hb].
    apply andb_true_iff;split;[apply andb_true_iff;split;[apply IHe1|apply IHe2]|apply IHe3];assumption.
  - apply IHe;assumption.
Qed.
Lemma abstract_bound:forall e names us holes d,Forall(Frame d)holes->
  bvarBound(targetAbs names us holes e)<=bvarBound e.
Proof.
  induction e;intros names us holes d hh;cbn[targetAbs bvarBound];try lia.
  - pose proof(proj1(proj2(constant names us holes d n l hh)))as hc;cbn[targetAbs]in hc;lia.
  - specialize(IHe1 names us holes d hh);specialize(IHe2 names us holes d hh);lia.
  - specialize(IHe1 names us holes d hh);specialize(IHe2 names us holes d hh);lia.
  - specialize(IHe1 names us holes d hh);specialize(IHe2 names us holes d hh);lia.
  - specialize(IHe1 names us holes d hh);specialize(IHe2 names us holes d hh);specialize(IHe3 names us holes d hh);lia.
  - apply(IHe names us holes d hh).
Qed.
Lemma abstract_leaves:forall e names us holes d,Forall(Frame d)holes->LeavesBounded e->
  LeavesBounded(targetAbs names us holes e).
Proof.
  induction e;intros names us holes d hh hl;cbn[targetAbs];try exact hl.
  - exact(proj2(proj2(constant names us holes d n l hh))).
  - intros leaf hi;apply in_app_iff in hi;destruct hi as[hi|hi].
    + apply(IHe1 names us holes d hh);[intros z hz;apply hl;apply in_or_app;left;exact hz|exact hi].
    + apply(IHe2 names us holes d hh);[intros z hz;apply hl;apply in_or_app;right;exact hz|exact hi].
  - intros leaf hi;apply in_app_iff in hi;destruct hi as[hi|hi].
    + apply(IHe1 names us holes d hh);[intros z hz;apply hl;apply in_or_app;left;exact hz|exact hi].
    + apply(IHe2 names us holes d hh);[intros z hz;apply hl;apply in_or_app;right;exact hz|exact hi].
  - intros leaf hi;apply in_app_iff in hi;destruct hi as[hi|hi].
    + apply(IHe1 names us holes d hh);[intros z hz;apply hl;apply in_or_app;left;exact hz|exact hi].
    + apply(IHe2 names us holes d hh);[intros z hz;apply hl;apply in_or_app;right;exact hz|exact hi].
  - intros leaf hi;cbn[fvarLeaves]in hi;repeat rewrite in_app_iff in hi;destruct hi as[hi|[hi|hi]].
    + apply(IHe1 names us holes d hh);[intros z hz;apply hl;apply in_or_app;left;exact hz|exact hi].
    + apply(IHe2 names us holes d hh);[intros z hz;apply hl;apply in_or_app;right;apply in_or_app;left;exact hz|exact hi].
    + apply(IHe3 names us holes d hh);[intros z hz;apply hl;apply in_or_app;right;apply in_or_app;right;exact hz|exact hi].
  - apply(IHe names us holes d hh hl).
Qed.
Theorem abstract:forall e names us holes d,Forall(Frame d)holes->Frame d e->Frame d(targetAbs names us holes e).
Proof.
  intros e names us holes d hh[hw[hb hl]];split;[apply abstract_scope;assumption|split].
  - pose proof(abstract_bound e names us holes d hh);lia.
  - apply(abstract_leaves e names us holes d hh hl).
Qed.
Theorem canonical:forall e params d,Forall(Frame d)params->fvarRange e<=length params->bvarBound e=0->
  Frame d(targetCanonParams params e).
Proof.
  intros e params d hp hr hb;unfold targetCanonParams.
  destruct(NestCrestFrames.replaced e(nth_error params)d(length params)hr)as[hw hl].
  - intros i hi;destruct(nth_error params i)as[h|]eqn:hh.
    + exists h;split;[reflexivity|exact(proj1(Forall_forall _ _)hp h(nth_error_In _ _ hh))].
    + apply nth_error_None in hh;lia.
  - split;[exact hw|split;[|exact hl]].
    pose proof(CrestBindingSyntax.replace_bounded e(nth_error params)
      ltac:(intros i h hh;exact(proj1(proj2(proj1(Forall_forall _ _)hp h(nth_error_In _ _ hh))))));lia.
Qed.
Theorem holes:forall tys base,Forall(Frame base)tys->Forall(Frame(base+length tys))(targetHoles tys base).
Proof.
  intros tys base ht;unfold targetHoles;apply Forall_forall;intros e he;apply in_map_iff in he as[i[he hi]];subst e.
  apply in_seq in hi;destruct(proj1(Forall_forall _ _)ht(nth i tys defaultExpr)(@nth_In Expr i tys defaultExpr ltac:(lia)))as[hw[hb hl]].
  split;[apply andb_true_iff;split;[apply Nat.ltb_lt;lia|apply(wscoped_mono _ base);[lia|exact hw]]|split;[reflexivity|]].
  intros leaf[h|h];[subst leaf;exact hb|exact(hl leaf h)].
Qed.
End ClassComparisonFrames.
Print Assumptions ClassComparisonFrames.canonical.
Print Assumptions ClassComparisonFrames.holes.
