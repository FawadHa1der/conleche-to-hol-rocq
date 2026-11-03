(** Reusable structural and semantic facts for extending the source context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity
  MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBinder.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Lemma frame_weaken : forall d e, Frame d e -> Frame (S d) e.
Proof. intros d e [hw [hb hl]]; split; [exact (wscoped_mono e d (S d) ltac:(lia) hw)|auto]. Qed.
Lemma frame_new : forall d A, Frame d A -> Frame (S d) (EFVar d A).
Proof.
  intros d A hf; change (Frame (S d) (instantiate1 (EBVar 0) (EFVar d A) 0)).
  apply frame_open; [exact hf|reflexivity|cbn; lia|intros l h; contradiction].
Qed.
Lemma read_new : forall d A, readAt (S d) (EFVar d A)=EBVar 0.
Proof. intros; cbn [readAt closeN]; f_equal; lia. Qed.
Lemma read_weaken : forall d e, Frame d e -> readAt (S d) e=liftN 1 0 (readAt d e).
Proof. intros d e [hw [hb hl]]; apply read_next; [apply wscoped_range; exact hw|exact hb]. Qed.
Section Contexts.
Context {V : Type} `{ST : SetTheory V}.
Variable (cv : Name -> (Name -> nat) -> V) (env : Env) (phi : Name -> nat).
Lemma ctx_new : forall d gamma A, Frame d A -> CtxOkS cv env phi d gamma A ->
  CtxOkS cv env phi (S d) (readAt d A::gamma) (EFVar d A).
Proof.
  intros d gamma A hf hc; change (CtxOkS cv env phi (S d) (readAt d A::gamma) (instantiate1 (EBVar 0) (EFVar d A) 0)).
  apply ctx_open; [exact hc|split; [exact (proj1 hc)|intros i ty h; contradiction]|exact hf|intros l h; contradiction].
Qed.
Lemma gr_new : forall d gamma A rho x, Frame d A -> CtxOkS cv env phi d gamma A ->
  LeavesGr cv env phi d A rho -> GradedTy cv env phi rho (readAt d A) ->
  LeavesGr cv env phi (S d) (EFVar d A) (push x rho).
Proof.
  intros d gamma A rho x hf hc hg hA.
  change (LeavesGr cv env phi (S d) (instantiate1 (EBVar 0) (EFVar d A) 0) (push x rho)).
  apply (leaves_gr_open cv env phi d gamma A (EBVar 0) rho x);
    [exact hc|split; [exact (proj1 hc)|intros i ty h; contradiction]|exact hf|intros l h; contradiction|exact hg|intros i ty h; contradiction|exact hA].
Qed.
Lemma interp_weaken : forall d e rho x, Frame d e ->
  interp cv env phi (push x rho) (readAt (S d) e)=interp cv env phi rho (readAt d e).
Proof. intros; rewrite read_weaken by assumption; apply interp_liftN_zero_push. Qed.
Lemma wd_weaken : forall d e rho x, Frame d e ->
  WellDenoted cv env phi (push x rho) (readAt (S d) e) <-> WellDenoted cv env phi rho (readAt d e).
Proof. intros; rewrite read_weaken by assumption; apply WellDenoted_liftN_zero_push. Qed.
End Contexts.
End SourceBinder.
