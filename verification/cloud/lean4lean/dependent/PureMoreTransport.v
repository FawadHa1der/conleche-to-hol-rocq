(* SPDX-License-Identifier: Apache-2.0
   A rule set can change without changing the declarative theory.
   A comparison of all ordinary judgments suffices even for the pinned
   depth-sensitive product field. We recover both depths in the target
   environment using StratReduction instead of transporting annotations. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratReduction PullTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition IncludedTheory (E F : VEnv) : Prop :=
  forall U G x y T, VIsDefEq E U G x y T -> VIsDefEq F U G x y T.

Definition SameTheory (E F : VEnv) : Prop :=
  IncludedTheory E F /\ IncludedTheory F E.

Lemma theory_inclusion E F :
  VEnvWF F ->
  (forall c ci, venv_constants E c = Some ci -> venv_constants F c = Some ci) ->
  (forall df, venv_defeqs E df -> Derivable F df) ->
  IncludedTheory E F.
Proof.
  intros wf cst eqs U G x y T h. induction h.
  - now apply VDF_bvar.
  - now apply VDF_symm.
  - eapply VDF_trans; eassumption.
  - now apply VDF_sortDF.
  - eapply VDF_constDF; [apply cst| | | |]; eassumption.
  - eapply VDF_appDF; eassumption.
  - eapply VDF_lamDF; eassumption.
  - eapply VDF_forallEDF; eassumption.
  - eapply VDF_defeqDF; eassumption.
  - now apply VDF_beta.
  - now apply VDF_eta.
  - eapply VDF_proofIrrel; eassumption.
  - apply (VIsDefEq_weak0 G (VEnvWF_closed wf)).
    exact (VIsDefEq_instL H0 (eqs _ H)).
Qed.

Lemma theory_context E F U G :
  IncludedTheory E F -> VCtxWF E U G -> VCtxWF F U G.
Proof.
  intros sub. induction G as [|A G ih]; intro h; [exact I|].
  destruct h as [wg [u ty]]. split; [now apply ih|].
  exists u. apply sub. exact ty.
Qed.

Theorem same_theory_preserves E F :
  VEnvWF E -> VEnvWF F -> SameTheory E F ->
  DefEqInjectivity E -> DefEqInjectivity F.
Proof.
  intros we wf [toF toE] inj.
  destruct (proj1 (strat_injectivity_iff we) inj) as [s [pi [apart down]]].
  apply (proj2 (strat_injectivity_iff wf)). split.
  - intros U G u v wg [w h].
    exact (s U G u v (theory_context toE wg) (ex_intro _ w (toE _ _ _ _ _ h))).
  - split.
    + intros U G A B C D wg [w h].
      destruct (pi U G A B C D (theory_context toE wg)
        (ex_intro _ w (toE _ _ _ _ _ h))) as [[u ac] [v bd]].
      split; [exists u | exists v]; apply toF; assumption.
    + split.
      * intros U G u A B wg [w h].
        exact (apart U G u A B (theory_context toE wg)
          (ex_intro _ w (toE _ _ _ _ _ h))).
      * intros U n k G H x y wh lift [T eq].
        destruct (down U n k G H x y (theory_context toE wh) lift
          (ex_intro _ T (toE _ _ _ _ _ eq))) as [A d].
        exists A. apply toF. exact d.
Qed.

Corollary same_theory_injectivity E F :
  VEnvWF E -> VEnvWF F -> SameTheory E F ->
  (DefEqInjectivity E <-> DefEqInjectivity F).
Proof.
  intros we wf both. split; [exact (same_theory_preserves we wf both)|].
  exact (same_theory_preserves wf we (conj (proj2 both) (proj1 both))).
Qed.

Lemma derivable_wf E df :
  VEnvWF E -> Derivable E df -> VDefEqWF E df.
Proof.
  intros wf h. split; [exact (VIsDefEq_refl_l h)|].
  split; [exact (VIsDefEq_refl_r h)|].
  exact (VIsDefEq_closedN (VEnvWF_closed wf) h (I : VCtxClosed [])).
Qed.

Lemma raw_equations_spec E dfs df :
  venv_defeqs (venv_add_raw_defeqs E dfs) df <->
  In df dfs \/ venv_defeqs E df.
Proof.
  revert E. induction dfs as [|d ds ih]; intro E; simpl; [tauto|].
  rewrite ih. simpl. intuition congruence.
Qed.

Lemma raw_constants E dfs n :
  venv_constants (venv_add_raw_defeqs E dfs) n = venv_constants E n.
Proof.
  revert E. induction dfs as [|d ds ih]; intro E; [reflexivity|].
  simpl. rewrite ih. reflexivity.
Qed.

(** This is an exact criterion for conservativity with well-formed output.
    The condition is sufficient, not necessary, for injectivity alone. *)
Theorem conservative_rules E dfs :
  VEnvWF E ->
  (VEnvWF (venv_add_raw_defeqs E dfs) /\
   SameTheory E (venv_add_raw_defeqs E dfs) <->
   forall df, In df dfs -> Derivable E df).
Proof.
  intro we. split.
  - intros [wf [_ back]] df mem.
    apply back. exact (VIsDefEq_extra0 wf (venv_add_raw_defeqs_mem E mem)).
  - intro known. split.
    + apply (proj1 (venv_add_raw_defeqs_wf we
        (fun d h => derivable_wf we (known d h)))).
    + split.
      * intros U G x y T h. exact (VEnvOrdered_preserve_VIsDefEq (venv_add_raw_defeqs_ordered E dfs) h).
      * apply theory_inclusion; [exact we| |].
        -- intros n ci h. now rewrite raw_constants in h.
        -- intros df h. apply raw_equations_spec in h as [h|h].
           ++ exact (known _ h).
           ++ exact (VIsDefEq_extra0 we h).
Qed.

Theorem injectivity_rules E dfs :
  VEnvWF E -> (forall df, In df dfs -> Derivable E df) ->
  (DefEqInjectivity E <-> DefEqInjectivity (venv_add_raw_defeqs E dfs)).
Proof.
  intros we known. destruct (proj2 (conservative_rules dfs we) known) as [wf same].
  exact (same_theory_injectivity we wf same).
Qed.

Definition ProofRule (E : VEnv) (df : VDefEq) :=
  VHasType E (vdf_uvars df) [] (vdf_type df) (VSort VLZero).

Theorem proof_rule_known E df :
  VDefEqWF E df -> ProofRule E df -> Derivable E df.
Proof. intros [l [r _]] p. exact (VDF_proofIrrel p l r). Qed.

Corollary injectivity_proof_rules E dfs :
  VEnvWF E -> (forall df, In df dfs -> VDefEqWF E df /\ ProofRule E df) ->
  (DefEqInjectivity E <-> DefEqInjectivity (venv_add_raw_defeqs E dfs)).
Proof.
  intros wf proofs. apply injectivity_rules; [exact wf|].
  intros d h. destruct (proofs d h) as [ok pr]. exact (proof_rule_known ok pr).
Qed.

Print Assumptions theory_inclusion.
Print Assumptions same_theory_injectivity.
Print Assumptions conservative_rules.
Print Assumptions injectivity_rules.
Print Assumptions proof_rule_known.
Print Assumptions injectivity_proof_rules.
