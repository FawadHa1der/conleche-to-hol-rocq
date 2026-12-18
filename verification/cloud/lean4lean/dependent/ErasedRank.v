(** Exactly one universe admits unconditional proof irrelevance in
    any well-formed LeanPort theory satisfying the four fields. The
    dependent two-constructor recursor internalizes the test. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import ProofBranches Elimination EliminationExact StratPositive
  StratChain StratClosed StratGeneric.
Import ListNotations Branches Elim.
Set Implicit Arguments.
Unset Strict Implicit.

Definition erased_rank E U v :=
  forall G T x y, VCtxWF E U G -> VHasType E U G T (VSort v) ->
    VHasType E U G x T -> VHasType E U G y T -> VIsDefEq E U G x y T.

(** The raw definition above tests only the original, unspecialized
    derivation. A polymorphic rank may be 0 at some assignments and
    positive at others. The next predicate also asks about instances. *)
Definition erased_instances E U v :=
  forall W us, length us = U -> Forall (vlevel_wf W) us ->
    erased_rank E W (vlevel_inst us v).

Lemma erased_zero E U v :
  vlevel_equiv v VLZero -> erased_instances E U v.
Proof.
  intros eq W us _ ok G T x y wg ty a b.
  exact (VDF_proofIrrel
    (VDF_defeqDF (@VDF_sortDF E W G _ VLZero (vlevel_inst_wf_any v ok)
      I (vlevel_inst_equiv us eq)) ty) a b).
Qed.

Theorem erased_exact E U v :
  VEnvWF E -> DefEqInjectivity E -> vlevel_wf U v ->
  (erased_instances E U v <-> vlevel_equiv v VLZero).
Proof.
  intros wf inj wv. split; [|apply erased_zero].
  intro irr. apply (strat_rank_zero wv).
  pose (ls := repeat 1 U).
  destruct (vlevel_eval ls v) as [|n] eqn:k.
  - exact k.
  - exfalso.
    pose proof (strat_subst_wf ls) as ok.
    pose proof (strat_subst_eval ls v) as same. rewrite k in same.
    exact (any_rank_separates wf inj (strat_numeral_wf n)
      (vlevel_inst_wf_any v ok) (vlevel_equiv_symm same)
      (irr 0 _ ltac:(unfold ls; now rewrite length_map, repeat_length) ok)).
Qed.

Theorem recursor_erases {U v E} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  erased_instances E U v.
Proof.
  intros wv add W us len ok.
  pose proof (VIsDefEq_instL ok (branches wv add)) as br.
  exact (all_branches (proj1 (signature add)) (VEnvDeclsWF_to_VEnvWF (step wv add))
    (vlevel_inst_wf_any v ok) br).
Qed.

Definition safe_target U v := Nat.eqb (vlevel_eval (repeat 1 U) v) 0.

Theorem safe_target_exact {E U v} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  (safe_target U v = true <-> DefEqInjectivity E).
Proof.
  intros wv add. unfold safe_target. rewrite Nat.eqb_eq, (elimination_exact wv add).
  split; [exact (strat_rank_zero wv)|intro eq; exact (eq (repeat 1 U))].
Qed.

(** A single universe-polymorphic recursor equates all inhabitants of
    every type. In particular it converts a provable proposition into
    bottom, so merely accepting its two computations proves bottom. *)
Theorem polymorphic_erases E :
  venv_add_induct venv_empty (decl 1 (VLParam 0)) = Some E ->
  forall U v, vlevel_wf U v -> erased_rank E U v.
Proof.
  intros add U v wv.
  exact (@recursor_erases 1 (VLParam 0) E (Nat.lt_0_succ 0) add U [v] eq_refl
    (Forall_cons v wv (Forall_nil _))).
Qed.

Theorem polymorphic_bottom E :
  venv_add_induct venv_empty (decl 1 (VLParam 0)) = Some E ->
  VHasType E 0 [] (VLam strat_bottom (VBVar 0)) strat_bottom.
Proof.
  intro add.
  pose proof (strat_bottom_typed E 0 []) as bot.
  pose proof (@strat_prop_product E 0 [] _ _ _ VLZero I bot (strat_bottom_typed E 0 [strat_bottom])) as tt.
  pose proof (@polymorphic_erases E add 0 (VLSucc VLZero) I [] (VSort VLZero)
    _ _ I (VHasType_sort E 0 [] VLZero I) tt bot) as eq.
  exact (VDF_defeqDF eq
    (VHasType_lam bot (@VHasType_bvar E 0 [strat_bottom] 0 _ (VLookupZero strat_bottom [])))).
Qed.

Print Assumptions erased_exact.
Print Assumptions recursor_erases.
Print Assumptions safe_target_exact.
Print Assumptions polymorphic_erases.
Print Assumptions polymorphic_bottom.
