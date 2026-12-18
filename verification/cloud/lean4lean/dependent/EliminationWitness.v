(** A single fixed term detects all invalid target levels in this family.
    No semantic consistency axiom is necessary. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas SubstTheory
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import ProofBranches Elimination EliminationExact ErasedRank
  StratChain StratClosed StratGeneric StratPositive.
Import ListNotations Branches Elim.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).
Definition witness := VLam strat_bottom (VBVar 0).

Lemma witness_forbidden E U :
  VEnvWF E -> DefEqInjectivity E -> ~ VHasType E U [] witness strat_bottom.
Proof.
  intros wf inj ty.
  pose proof (strat_bottom_typed E U []) as bot.
  pose proof (VHasType_lam bot
    (@VHasType_bvar E U [strat_bottom] 0 _ (VLookupZero strat_bottom []))) as tr.
  destruct (@VIsDefEq_uniq_same E U [] _ _ _ _ _ wf inj I ty tr) as [v eq].
  destruct (@VIsDefEqU_forallE_inv E U [] _ _ _ _ wf inj I (ex_intro _ _ eq))
    as [[s imp] _].
  exact (@defeq_sort_forallE_inv E inj U [] _ _ _ I (ex_intro _ _ imp)).
Qed.

Lemma erased_props {E U v} (n : nat) :
  VEnvWF E -> vlevel_wf U v ->
  vlevel_equiv v (VLSucc (strat_numeral n)) ->
  erased_rank E U v ->
  forall G P Q, VCtxWF E U G -> VHasType E U G P prop -> VHasType E U G Q prop ->
    VIsDefEq E U G P Q prop.
Proof.
  intros wf wv eq erase G P Q wg a b.
  destruct n as [|n].
  - exact (erase G _ _ _ wg (VDF_defeqDF
      (@VDF_sortDF E U G (VLSucc VLZero) v I wv (vlevel_equiv_symm eq))
      (VHasType_sort E U G VLZero I)) a b).
  - set (d := strat_numeral n).
    assert (wd : vlevel_wf U d) by (exact (@vlevel_wf_mono 0 U d (Nat.le_0_l U) (strat_numeral_wf n))).
    set (A := VSort (VLSucc d)).
    pose proof (VHasType_sort E U G (VLSucc d) wd) as dom.
    pose proof (VHasType_sort E U G d wd) as z.
    assert (t : VHasType E U G (VForallE A prop) (VSort v)).
    { eapply VDF_defeqDF; [|exact (VHasType_forallE dom (VHasType_sort E U (A :: G) VLZero I))].
      apply VDF_sortDF; [split; [exact wd|exact I]|exact wv|].
      intro ls. rewrite (eq ls). cbn. unfold d. cbn. lia. }
    pose proof (VIsDefEq_weak A (VEnvWF_closed wf) a) as a'.
    pose proof (VIsDefEq_weak A (VEnvWF_closed wf) b) as b'.
    pose proof (erase G _ _ _ wg t (VHasType_lam dom a') (VHasType_lam dom b')) as e.
    pose proof (VDF_trans (VDF_symm (VDF_beta a' z))
      (VDF_trans (VDF_appDF e z) (VDF_beta b' z))) as out.
    rewrite !vinst0_vlift in out. exact out.
Qed.

Theorem unsafe_witness {E U v} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  safe_target U v = false -> VHasType E 0 [] witness strat_bottom.
Proof.
  intros wv add bad.
  pose proof (VEnvDeclsWF_to_VEnvWF (step wv add)) as wf.
  set (ls := repeat 1 U). unfold safe_target in bad.
  pose proof (strat_subst_eval ls v) as same.
  destruct (vlevel_eval ls v) as [|n] eqn:k.
  - unfold ls in k. rewrite k in bad. discriminate.
  - pose proof (strat_subst_wf ls) as ok.
    pose proof (recursor_erases wv add
      ltac:(unfold ls; now rewrite length_map, repeat_length) ok) as irr.
    pose proof (strat_bottom_typed E 0 []) as bot.
    pose proof (@strat_prop_product E 0 [] _ _ _ VLZero I bot
      (strat_bottom_typed E 0 [strat_bottom])) as tt.
    pose proof (@erased_props E 0 _ n wf (vlevel_inst_wf_any v ok) same irr [] _ _ I tt bot) as e.
    exact (VDF_defeqDF e
      (VHasType_lam bot (@VHasType_bvar E 0 [strat_bottom] 0 _ (VLookupZero strat_bottom [])))).
Qed.

Theorem witness_exact {E U v} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  (DefEqInjectivity E <-> ~ VHasType E 0 [] witness strat_bottom).
Proof.
  intros wv add. split.
  - exact (@witness_forbidden E 0 (VEnvDeclsWF_to_VEnvWF (step wv add))).
  - intro exclude. apply (proj1 (safe_target_exact wv add)).
    destruct (safe_target U v) eqn:k; [reflexivity|]. exfalso. exact (exclude (unsafe_witness wv add k)).
Qed.

Print Assumptions witness_forbidden.
Print Assumptions erased_props.
Print Assumptions unsafe_witness.
Print Assumptions witness_exact.
