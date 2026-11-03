(** Frames and exact leaf/context links of the source certificate application,
    including both one- and two-hypothesis characteristic clauses. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Semantics BlockPositivity MajorPreparation OpenTyping
  SourceFrame SourceConstants SourceReduction NatEquationContext NatWfChecks NatWfContext.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfApplied.
Import BlockPositivity MajorPreparation OpenTyping SourceFrame NatEquationContext NatWfChecks NatWfContext.
Lemma allowed_app : forall h1 h2 f a, Allowed h1 h2 f -> Allowed h1 h2 a -> Allowed h1 h2 (EApp f a).
Proof. intros h1 h2 f a hf ha i ty hi; cbn [fvarLeaves] in hi; apply in_app_iff in hi; destruct hi; auto. Qed.
Lemma allowed_fvar : forall h1 h2 i ty,
  ((i<2 /\ ty=natTy) \/ (i=2 /\ ty=h1) \/ (i=3 /\ ty=h2)) ->
  NatLeaves ty -> Allowed h1 h2 (EFVar i ty).
Proof.
  intros h1 h2 i ty h hl j T hi; cbn [fvarLeaves] in hi; destruct hi as [he|hi].
  - inversion he; subst; exact h.
  - left; exact (hl j T hi).
Qed.
Lemma nat_leaves : NatLeaves natTy.
Proof. intros i ty hi; contradiction. Qed.
Lemma nat_frame : forall d, Frame d natTy.
Proof. intros; apply SourceConstants.closed_frame; reflexivity. Qed.
Lemma base : forall proof h1 h2,
  hasFvar proof=false -> bvarBound proof=0 ->
  Frame 4 (EApp (EApp proof (EFVar 0 natTy)) (EFVar 1 natTy)) /\
  Allowed h1 h2 (EApp (EApp proof (EFVar 0 natTy)) (EFVar 1 natTy)).
Proof.
  intros proof h1 h2 hf hb; split.
  - apply SourceReduction.frame_app; split.
    + apply SourceReduction.frame_app; split.
      * apply SourceConstants.closed_frame; assumption.
      * apply fvar_frame; [lia|apply nat_frame].
    + apply fvar_frame; [lia|apply nat_frame].
  - apply allowed_app; [apply allowed_app|].
    + intros i ty hi; rewrite (SourceConstants.closed_leaves proof hf) in hi; contradiction.
    + apply allowed_fvar; [left; split; [lia|reflexivity]|exact nat_leaves].
    + apply allowed_fvar; [left; split; [lia|reflexivity]|exact nat_leaves].
Qed.
Theorem one : forall proof h1 h2,
  hasFvar proof=false -> bvarBound proof=0 -> Frame 2 h1 -> NatLeaves h1 ->
  Frame 4 (divModCertApplied proof [h1]) /\ Allowed h1 h2 (divModCertApplied proof [h1]).
Proof.
  intros proof h1 h2 hp hb hf hl; destruct (base proof h1 h2 hp hb) as [hfb hab]; split.
  - cbn [divModCertApplied]; apply SourceReduction.frame_app; split; [exact hfb|apply fvar_frame; [lia|exact hf]].
  - cbn [divModCertApplied]; apply allowed_app; [exact hab|].
    apply allowed_fvar; [right; left; auto|exact hl].
Qed.
Theorem two : forall proof h1 h2,
  hasFvar proof=false -> bvarBound proof=0 -> Frame 2 h1 -> NatLeaves h1 -> Frame 2 h2 -> NatLeaves h2 ->
  Frame 4 (divModCertApplied proof [h1;h2]) /\ Allowed h1 h2 (divModCertApplied proof [h1;h2]).
Proof.
  intros proof h1 h2 hp hb hf1 hl1 hf2 hl2; destruct (one proof h1 h2 hp hb hf1 hl1) as [hf ha]; split.
  - change (Frame 4 (EApp (divModCertApplied proof [h1]) (EFVar 3 h2))).
    apply SourceReduction.frame_app; split; [exact hf|apply fvar_frame; [lia|exact (frame_mono h2 2 3 ltac:(lia) hf2)]].
  - change (Allowed h1 h2 (EApp (divModCertApplied proof [h1]) (EFVar 3 h2))).
    apply allowed_app; [exact ha|apply allowed_fvar; [right; right; auto|exact hl2]].
Qed.
End NatWfApplied.
Print Assumptions NatWfApplied.two.
