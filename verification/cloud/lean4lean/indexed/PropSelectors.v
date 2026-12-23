(** Between proof irrelevance and S(1) there is a fixed-domain test.
    These two functions select propositions, without quantifying over
    arbitrary types. The comparison uses the displayed common type. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StrengthClosed StratChain Spectrum Universal
  RankTransfer Stuck GenericProgram.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).
Definition select i := VLam prop (VLam prop (VBVar i)).
Definition selectors E :=
  VIsDefEq E 0 [] (select 1) (select 0) (VForallE prop (VForallE prop prop)).
Definition prop_equations E :=
  forall U G P Q, VCtxWF E U G -> VHasType E U G P prop ->
    VHasType E U G Q prop -> VIsDefEq E U G P Q prop.

Lemma selector_bodies E : VEnvWF E -> selectors E ->
  VIsDefEq E 0 [prop;prop] (VBVar 1) (VBVar 0) prop.
Proof.
  intros wf h. pose proof (VEnvWF_closed wf) as cl.
  pose proof (VHasType_sort E 0 [prop] VLZero I) as ty.
  assert (x : VHasType E 0 [prop;prop] (VBVar 1) prop) by (apply VDF_bvar;vlk).
  assert (y : VHasType E 0 [prop;prop] (VBVar 0) prop) by (apply VDF_bvar;vlk).
  exact (apply_at_fresh cl (apply_at_fresh cl h
    (VHasType_lam ty x) (VHasType_lam ty y)) x y).
Qed.

Theorem prop_selector_test E : VEnvWF E -> (selectors E <-> prop_equations E).
Proof.
  intro wf. split.
  - intros h U G P Q wg p q.
    pose proof (VCtxSubstEq_cons_explicit (VCtxSubstEq_nil E U G vsubst_id vsubst_id)
      (VHasType_sort E U [] VLZero I) p) as s.
    pose proof (VCtxSubstEq_cons_explicit s (VHasType_sort E U [prop] VLZero I) q) as t.
    exact (VIsDefEq_substDF wf wg t
      (VIsDefEq_instL (Forall_nil (vlevel_wf U)) (selector_bodies wf h))).
  - intro all.
    pose proof (VHasType_sort E 0 [] VLZero I) as a.
    pose proof (VHasType_sort E 0 [prop] VLZero I) as b.
    refine (VDF_lamDF a (VDF_lamDF b (all _ _ _ _
      (strat_cons (@strat_cons E 0 [] _ _ I a) b) _ _)));
      apply VDF_bvar; vlk.
Qed.

Theorem first_rank_selects E : VEnvWF E -> at_number E 1 -> selectors E.
Proof.
  intros wf one. apply (proj2 (prop_selector_test wf)). intros U G P Q wg p q.
  exact (@numeric_erasure E 1 U wf one G prop P Q wg (VHasType_sort E U G VLZero I) p q).
Qed.

Theorem selectors_program E : VEnvWF E -> selectors E -> universal_programs E.
Proof.
  intros wf sel. apply paths_universal. intros U G P Q wg p q.
  exact (cast_edge (proj1 (prop_selector_test wf) sel U G P Q wg p q)).
Qed.

(** Rank uniqueness is used only to compress arbitrary paths into one
    equality, then to recover the exact result universe. *)
Theorem program_selectors E : VEnvWF E -> RankUnique E ->
  (universal_programs E <-> selectors E).
Proof.
  intros wf ranks. split; [|exact (selectors_program wf)].
  intro all. apply (proj2 (prop_selector_test wf)). intros U G P Q wg p q.
  destruct (rank_cast wf ranks wg (proj1 (universal_iff_paths wf) all U G P Q wg p q))
    as [u eq].
  exact (VDF_defeqDF (@VDF_sortDF E U G u VLZero (VIsDefEq_sort_r wf wg eq) I
    (ranks U G P u VLZero wg (VIsDefEq_refl_l eq) p)) eq).
Qed.

Print Assumptions selector_bodies.
Print Assumptions prop_selector_test.
Print Assumptions first_rank_selects.
Print Assumptions selectors_program.
Print Assumptions program_selectors.
