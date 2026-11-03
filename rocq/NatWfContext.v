(** The exact depth-four telescope used to apply WF certificates, with
    actual annotated hypothesis leaves and no context oracle. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockPositivity MajorPreparation
  OpenTyping SourceFrame SourceContext SourceConstants SourceReduction LiteralSound NatEquationContext NatWfChecks.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfContext.
Import BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext NatEquationContext NatWfChecks.
Definition gamma4 h1 h2 := [readAt 3 h2;readAt 2 h1;natTy;natTy].
Definition Allowed h1 h2 e := forall i ty, In (i,ty) (fvarLeaves e) ->
  (i<2 /\ ty=natTy) \/ (i=2 /\ ty=h1) \/ (i=3 /\ ty=h2).
Lemma nat_allowed : forall h1 h2 e, NatLeaves e -> Allowed h1 h2 e.
Proof. intros h1 h2 e h i ty hi; left; apply h; exact hi. Qed.
Lemma fvar_frame : forall d i ty, i<d -> Frame i ty -> Frame d (EFVar i ty).
Proof.
  intros d i ty hi [hw [hb hl]]; unfold Frame; split.
  - unfold WScoped; cbn [wscopedB]; apply Bool.andb_true_iff; split; [apply Nat.ltb_lt; exact hi|exact hw].
  - split; [reflexivity|intros l hin]; cbn [fvarLeaves] in hin.
    destruct hin as [he|hin]; [subst l; exact hb|apply hl; exact hin].
Qed.
Lemma frame_mono : forall e d d', d<=d' -> Frame d e -> Frame d' e.
Proof. intros e d d' hd [hw hrest]; split; [eapply wscoped_mono; eauto|exact hrest]. Qed.
Section Context.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Hypothesis nat_decl : LiteralSound.MonoDecl env natName (ESort (LSucc LZero)).
Lemma context : forall h1 h2 e, Frame 4 e -> Allowed h1 h2 e ->
  CtxOkS (em_cval m) env phi 4 (gamma4 h1 h2) e.
Proof.
  intros h1 h2 e [hw [hb hl]] ha; apply ctx_from_lookup; [reflexivity|exact hw|exact hl|].
  intros i ty hi; destruct (ha i ty hi) as [[hbnd ->]|[[-> ->]|[-> ->]]]; try reflexivity.
  assert (i=0 \/ i=1) by lia; destruct H; subst; reflexivity.
Qed.
Lemma grading : forall h1 h2 e rho, Allowed h1 h2 e ->
  GradedTy (em_cval m) env phi rho (readAt 4 h1) ->
  GradedTy (em_cval m) env phi rho (readAt 4 h2) ->
  LeavesGr (em_cval m) env phi 4 e rho.
Proof.
  intros h1 h2 e rho ha hg1 hg2 i ty hi.
  destruct (ha i ty hi) as [[_ ->]|[[_ ->]|[_ ->]]]; try assumption.
  apply NatEquationContext.nat_grade; exact nat_decl.
Qed.
Lemma reading_push : forall d e rho x, Frame d e ->
  interp (em_cval m) env phi (push x rho) (readAt (S d) e)=interp (em_cval m) env phi rho (readAt d e).
Proof.
  intros d e rho x [hw [hb hl]]; rewrite (read_next d e) by (try exact hb; apply wscoped_range; exact hw).
  rewrite interp_liftN; apply interp_ext; apply shiftE_zero_push.
Qed.
Lemma grading_push : forall d e rho x, Frame d e ->
  GradedTy (em_cval m) env phi rho (readAt d e) ->
  GradedTy (em_cval m) env phi (push x rho) (readAt (S d) e).
Proof.
  intros d e rho x [hw [hb hl]] hg; rewrite (read_next d e) by (try exact hb; apply wscoped_range; exact hw).
  unfold GradedTy; rewrite WellDenoted_liftN_zero_push,interp_liftN.
  rewrite (interp_ext (em_cval m) env phi (readAt d e) (shiftE_zero_push x rho)); exact hg.
Qed.
Theorem sat : forall h1 h2 rho v1 v2,
  Frame 2 h2 -> Sat (em_cval m) env phi gamma rho ->
  GradedTy (em_cval m) env phi rho (readAt 2 h1) ->
  GradedTy (em_cval m) env phi rho (readAt 2 h2) ->
  v1 ∈ˢ interp (em_cval m) env phi rho (readAt 2 h1) ->
  v2 ∈ˢ interp (em_cval m) env phi rho (readAt 2 h2) ->
  Sat (em_cval m) env phi (gamma4 h1 h2) (push v2 (push v1 rho)).
Proof.
  intros h1 h2 rho v1 v2 hf hs hg1 hg2 hm1 hm2.
  unfold gamma4; apply Sat_cons; split.
  - apply Sat_cons; split; [exact hs|destruct hg1; tauto].
  - destruct (grading_push 2 h2 rho v1 hf hg2) as [hw ht]; split; [exact hw|split; [exact ht|]].
    rewrite (reading_push 2 h2 rho v1 hf); exact hm2.
Qed.
Theorem grades : forall h1 h2 rho v1 v2,
  Frame 2 h1 -> Frame 2 h2 ->
  GradedTy (em_cval m) env phi rho (readAt 2 h1) ->
  GradedTy (em_cval m) env phi rho (readAt 2 h2) ->
  GradedTy (em_cval m) env phi (push v2 (push v1 rho)) (readAt 4 h1) /\
  GradedTy (em_cval m) env phi (push v2 (push v1 rho)) (readAt 4 h2).
Proof.
  intros h1 h2 rho v1 v2 hf1 hf2 hg1 hg2; split; apply grading_push.
  - exact (frame_mono h1 2 3 ltac:(lia) hf1).
  - apply grading_push; assumption.
  - exact (frame_mono h2 2 3 ltac:(lia) hf2).
  - apply grading_push; assumption.
Qed.
End Context.
End NatWfContext.
Print Assumptions NatWfContext.sat.
