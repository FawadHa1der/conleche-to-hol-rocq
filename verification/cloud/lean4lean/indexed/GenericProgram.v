(** A single pure typing judgment characterizes universal arrow programming
    in *every* well-formed LeanPort environment. Different edges of a cast
    path may occur at different sorts. No rank uniqueness is assumed. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction Universal WeakHead StrengthClosed
  StratChain StratGeneric GenericRank.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).
Definition identity_test E := VHasType E 0 [prop] (render identity) (VBVar 0).
Definition prop_paths E :=
  forall U G P Q, VCtxWF E U G -> VHasType E U G P prop ->
    VHasType E U G Q prop -> cast_path E U G P Q.

Lemma product_path E U G A B C u :
  VHasType E U G A (VSort u) -> cast_path E U (A::G) B C ->
  cast_path E U G (VForallE A B) (VForallE A C).
Proof.
  intros a p. induction p.
  - exact (cast_edge (VDF_forallEDF a H)).
  - exact (cast_join IHp1 IHp2).
Qed.

(** The lambda may have been assigned a converted codomain. Peel the
    body variable back to its lookup type before reconstructing the Pi. *)
Lemma identity_path {E U G T} :
  VEnvWF E -> VCtxWF E U G -> VHasType E U G (render identity) T ->
  cast_path E U G (VForallE strat_bottom strat_bottom) T.
Proof.
  intros wf wg h.
  destruct (lambda_path wf wg h) as [B [_ [body tail]]].
  pose proof (strat_bottom_typed E U G) as bot.
  exact (cast_join (product_path bot
    (variable_path wf (strat_cons wg bot) (VLookupZero strat_bottom G) body)) tail).
Qed.

Lemma specialize_identity {E U G P} :
  VEnvWF E -> identity_test E -> VCtxWF E U G ->
  VHasType E U G P prop -> VHasType E U G (render identity) P.
Proof.
  intros wf test wg p.
  pose proof (VCtxSubstEq_cons_explicit (VCtxSubstEq_nil E U G vsubst_id vsubst_id)
    (VHasType_sort E U [] VLZero I) p) as s.
  exact (VIsDefEq_substDF wf wg s (VIsDefEq_instL (Forall_nil (vlevel_wf U)) test)).
Qed.

Theorem identity_paths E : VEnvWF E -> identity_test E -> prop_paths E.
Proof.
  intros wf h U G P Q wg p q.
  exact (cast_join (cast_reverse (identity_path wf wg (specialize_identity wf h wg p)))
    (identity_path wf wg (specialize_identity wf h wg q))).
Qed.

Section Render.
Context {E:VEnv} (paths : prop_paths E).

(** Open programs are allowed. A prefix of bottom-typed variables supplies
    exactly the free slots. The ambient context underneath is arbitrary. *)
Lemma program_bottom U G (wg : VCtxWF E U G) t : forall n, Arrows.scoped n t ->
  VHasType E U (repeat strat_bottom n ++ G) (render t) strat_bottom.
Proof.
  induction t as [i|a b ih|f ih x jh]; intros n sc; cbn [render].
  - apply VDF_bvar. now apply lookup_bottom.
  - pose proof (strat_bottom_typed E U (repeat strat_bottom n ++ G)) as bot.
    pose proof (@strat_prop_product E U _ _ _ _ VLZero I bot
      (strat_bottom_typed E U _)) as funty.
    exact (cast_apply (paths (prefix_wf n wg) funty bot)
      (VHasType_lam bot (ih (S n) sc))).
  - destruct sc as [hf hx].
    pose proof (strat_bottom_typed E U (repeat strat_bottom n ++ G)) as bot.
    pose proof (@strat_prop_product E U _ _ _ _ VLZero I bot
      (strat_bottom_typed E U _)) as funty.
    exact (VHasType_app (cast_apply (paths (prefix_wf n wg) bot funty)
      (ih n hf)) (jh n hx)).
Qed.

Theorem paths_universal : universal_programs E.
Proof.
  intros U G t P wg sc p.
  exact (cast_apply (paths wg (strat_bottom_typed E U G) p)
    (program_bottom wg sc)).
Qed.
End Render.

Theorem universal_iff_identity E :
  VEnvWF E -> (universal_programs E <-> identity_test E).
Proof.
  intro wf. split.
  - intro all. exact (all 0 [prop] identity (VBVar 0)
      (@strat_cons E 0 [] _ _ I (VHasType_sort E 0 [] VLZero I)) (le_n 1)
      (VDF_bvar (VLookupZero prop []))).
  - intro test. exact (paths_universal (identity_paths wf test)).
Qed.

Theorem universal_iff_paths E :
  VEnvWF E -> (universal_programs E <-> prop_paths E).
Proof.
  intro wf. split; [|exact (@paths_universal E)].
  intro all. exact (identity_paths wf (proj1 (universal_iff_identity wf) all)).
Qed.

Print Assumptions product_path.
Print Assumptions identity_path.
Print Assumptions specialize_identity.
Print Assumptions identity_paths.
Print Assumptions program_bottom.
Print Assumptions paths_universal.
Print Assumptions universal_iff_identity.
Print Assumptions universal_iff_paths.
