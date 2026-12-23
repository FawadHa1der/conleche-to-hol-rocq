(** Every untyped program, at every proposition. The hypotheses concern
    the actual LeanPort judgments, independently of the raw step relation. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead StratChain StratGeneric StratPositive
  Elimination EliminationWitness EliminationExact GenericRank ErasedRank Spectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).

(** The leaf assignment may mention the context. Lifting the right subtree
    keeps those references free when forming the nondependent arrow. *)
Fixpoint read_tree (p : nat -> VExpr) (t : tree) : VExpr :=
  match t with
  | leaf i => p i
  | arr a b => VForallE (read_tree p a) (vlift (read_tree p b))
  end.

Lemma tree_forms E U G p t :
  VEnvWF E -> (forall i, VHasType E U G (p i) prop) ->
  VHasType E U G (read_tree p t) prop.
Proof.
  intros wf hp. induction t; cbn [read_tree].
  - apply hp.
  - exact (@strat_prop_product E U G _ _ _ VLZero I IHt1
      (VIsDefEq_weak (read_tree p t1) (VEnvWF_closed wf) IHt2)).
Qed.

(** Each free variable is usable at bottom. The suffix can contain
    arbitrary assumptions. *)
Lemma lookup_bottom n i G : i < n ->
  VLookup (repeat strat_bottom n ++ G) i strat_bottom.
Proof.
  revert i. induction n; intros i h; [inversion h|].
  destruct i.
  - exact (VLookupZero strat_bottom _).
  - exact (VLookupSucc strat_bottom (IHn i (proj2 (Nat.succ_lt_mono i n) h))).
Qed.

Lemma prefix_wf E U n G : VCtxWF E U G ->
  VCtxWF E U (repeat strat_bottom n ++ G).
Proof.
  intro h. induction n; [exact h|].
  exact (strat_cons IHn (strat_bottom_typed E U _)).
Qed.

Section Universal.
Context {E : VEnv} (wf : VEnvWF E) (one : at_number E 1).

Lemma prop_cast U G x P Q :
  VCtxWF E U G -> VHasType E U G P prop -> VHasType E U G Q prop ->
  VHasType E U G x P -> VHasType E U G x Q.
Proof.
  intros wg p q h. exact (VDF_defeqDF (@numeric_erasure E 1 U wf one G prop
    P Q wg (VHasType_sort E U G VLZero I) p q) h).
Qed.

Theorem render_bottom U G (wg : VCtxWF E U G) t : forall n, Arrows.scoped n t ->
  VHasType E U (repeat strat_bottom n ++ G) (render t) strat_bottom.
Proof.
  induction t as [i|a b ih|f ih x jh]; intros n sc; cbn [render].
  - apply VDF_bvar. now apply lookup_bottom.
  - pose proof (strat_bottom_typed E U (repeat strat_bottom n ++ G)) as bot.
    pose proof (@strat_prop_product E U _ _ _ _ VLZero I bot
      (strat_bottom_typed E U _)) as funty.
    exact (prop_cast (prefix_wf n wg) funty bot (VHasType_lam bot (ih (S n) sc))).
  - destruct sc as [hf hx].
    pose proof (strat_bottom_typed E U (repeat strat_bottom n ++ G)) as bot.
    pose proof (@strat_prop_product E U _ _ _ _ VLZero I bot
      (strat_bottom_typed E U _)) as funty.
    exact (VHasType_app (prop_cast (prefix_wf n wg) bot funty (ih n hf)) (jh n hx)).
Qed.

Theorem render_prop U G t P :
  VCtxWF E U G -> Arrows.scoped 0 t -> VHasType E U G P prop ->
  VHasType E U G (render t) P.
Proof.
  intros wg sc p.
  exact (prop_cast wg (strat_bottom_typed E U G) p (render_bottom wg sc)).
Qed.

Theorem render_tree U G t p T :
  VCtxWF E U G -> Arrows.scoped 0 t -> (forall i, VHasType E U G (p i) prop) ->
  VHasType E U G (render t) (read_tree p T).
Proof. intros wg sc ty. exact (render_prop wg sc (tree_forms T wf ty)). Qed.

Theorem observational_split U G P pat :
  VCtxWF E U G -> VHasType E U G P prop ->
  VIsDefEq E U G (render identity) (render omega) P /\
  VWHNF E U pat G (render identity) /\
  (forall y, VWHRedS E U pat G (render omega) y -> ~ VWHNF E U pat G y).
Proof.
  intros wg p. split.
  - exact (VDF_proofIrrel p (render_prop (t:=identity) wg (le_n 1) p)
      (render_prop (t:=omega) wg (conj (conj (le_n 1) (le_n 1)) (conj (le_n 1) (le_n 1))) p)).
  - split; [apply VWHNF_lam|apply all_omega_diverges].
Qed.
End Universal.

Definition universal_programs E :=
  forall U G t P, VCtxWF E U G -> Arrows.scoped 0 t -> VHasType E U G P prop ->
    VHasType E U G (render t) P.

Lemma unsafe_one E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (Elim.decl U v) = Some E ->
  safe_target U v = false -> at_number E 1.
Proof.
  intros w add bad. pose proof (VEnvDeclsWF_to_VEnvWF (Elim.step w add)) as wf.
  apply (proj1 (first_positive wf)). exists U,v. split; [exact w|]. split.
  - intro z. unfold safe_target in bad. rewrite z in bad. discriminate.
  - exact (proj2 (projections_untyped_iff wf w) (recursor_erases w add)).
Qed.

Theorem universal_exact E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (Elim.decl U v) = Some E ->
  (universal_programs E <-> safe_target U v = false).
Proof.
  intros w add. pose proof (VEnvDeclsWF_to_VEnvWF (Elim.step w add)) as wf.
  split.
  - intro all. destruct (safe_target U v) eqn:s; [|reflexivity]. exfalso.
    exact (@witness_forbidden E 0 wf (proj1 (safe_target_exact w add) s)
      (all 0 [] identity strat_bottom I (le_n 1) (strat_bottom_typed E 0 []))).
  - intros bad W G t P wg sc p.
    exact (render_prop wf (unsafe_one w add bad) wg sc p).
Qed.

Print Assumptions tree_forms.
Print Assumptions lookup_bottom.
Print Assumptions prefix_wf.
Print Assumptions prop_cast.
Print Assumptions render_bottom.
Print Assumptions render_prop.
Print Assumptions render_tree.
Print Assumptions observational_split.
Print Assumptions unsafe_one.
Print Assumptions universal_exact.
