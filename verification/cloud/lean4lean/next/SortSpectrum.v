(** The second valuation observes the original level expression even
    when the first valuation hides differences at small levels. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratClosed StrengthClosed Elimination
  ErasedRank Spectrum Unbounded CollapseExact PureMoreTransport SelectorTheory TwoBound
  SparseGraph SparseUniverse SparseSpectrum Marked MarkedEval MarkedSound SortPath.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma detects_markers E n : (forall m, valid_rules n m E) -> detects E n.
Proof.
  intros rules W G u v wg path.
  assert (path_eq : forall A B, cast_path E W G A B -> forall m ls js,
    eqv (eval n m ls js (fun _ _ => False) A) (eval n m ls js (fun _ _ => False) B)).
  { induction 1 as [A B l h|A B C _ ih _ jh]; intros m ls js.
    - exact (proj1 (marked_sound (rules m) h (env_empty n m ls js G))).
    - exact (eqv_trans (ih m ls js) (jh m ls js)). }
  exact (proj1 (marked_exact n u v) (path_eq _ _ path)).
Qed.

Lemma detects_history {E W v n} :
  vlevel_wf W v -> venv_add_induct venv_empty (Elim.decl W v) = Some E ->
  bounded_by v n -> detects E n.
Proof.
  intros w add b. destruct (replace_exact w add) as [_ [toD _]].
  assert (rules : forall m, valid_rules n m (replace_rules E W v)) by
    (intro m; exact (@minimal_rules n m W v b)).
  intros U G x y wg path.
  apply (@detects_markers _ _ rules U G x y (theory_context toD wg)).
  induction path as [A B l h|A B C _ ih _ jh].
  - exact (cast_edge (toD U G A B _ h)).
  - exact (cast_join ih jh).
Qed.

Definition related v u r :=
  match ceiling v with None => True | Some n => link n u r end.

Section History.
Context {E:VEnv} {W:nat} {v:VLevel} (w:vlevel_wf W v)
  (add:venv_add_induct venv_empty (Elim.decl W v) = Some E).
Let wf := VEnvDeclsWF_to_VEnvWF (Elim.step w add).

Lemma finite_detection n : ceiling v = Some n -> detects E n /\ at_number E n.
Proof.
  intro c. split.
  - apply (detects_history w add). rewrite bound_iff, c. reflexivity.
  - exact (proj2 (finite_exact w add c n) (Nat.le_refl _)).
Qed.

Context {U:nat} {G:list VExpr} (wg:VCtxWF E U G).

Theorem sort_paths u r : vlevel_wf U u -> vlevel_wf U r ->
  (cast_path E U G (VSort u) (VSort r) <-> related v u r).
Proof.
  intros wu wr. unfold related. destruct (ceiling v) as [n|] eqn:c.
  - destruct (finite_detection c) as [sep s]. exact (cast_exact wf s wg sep wu wr).
  - split; [tauto|]. intro h. apply cast_edge with (u:=VLZero).
    apply (proj2 (proj2 (collapse_ceiling w add) c _ _ _ _ _ wg)).
    exact (conj wu (conj wr I)).
Qed.

Theorem sort_types u r : vlevel_wf U u -> vlevel_wf U r ->
  (VHasType E U G (VSort u) (VSort r) <-> related v (VLSucc u) r).
Proof.
  intros wu wr. rewrite <- (@sort_paths (VLSucc u) r wu wr).
  split; [apply (sort_path wf wg)|]. intro p. exact (cast_apply p (VHasType_sort E U G u wu)).
Qed.

Theorem sort_equalities u r : vlevel_wf U u -> vlevel_wf U r ->
  (VIsDefEqU E U G (VSort u) (VSort r) <-> related v (VLSucc u) (VLSucc r)).
Proof.
  intros wu wr. unfold related. destruct (ceiling v) as [n|] eqn:c.
  - destruct (finite_detection c) as [sep s]. exact (sort_equality wf s wg sep wu wr).
  - split; [tauto|]. intro h. exists (VSort VLZero).
    apply (proj2 (proj2 (collapse_ceiling w add) c _ _ _ _ _ wg)).
    exact (conj wu (conj wr I)).
Qed.

Theorem sort_joint u r T :
  VIsDefEq E U G (VSort u) (VSort r) T <->
    VHasType E U G (VSort u) T /\ VHasType E U G (VSort r) T.
Proof.
  split; [intro h; exact (conj (VIsDefEq_refl_l h) (VIsDefEq_refl_r h))|].
  intros [a b]. destruct (ceiling v) as [n|] eqn:c.
  - destruct (finite_detection c) as [sep s]. exact (shared_sort_type wf s wg sep a b).
  - pose proof (proj2 (collapse_ceiling w add) c) as all.
    apply (proj2 (all _ _ _ _ _ wg)). destruct (proj1 (all _ _ _ _ _ wg) a) as [p [_ q]].
    exact (conj p (conj (proj1 (proj1 (all _ _ _ _ _ wg) b)) q)).
Qed.
End History.

(** A counterexample to recovering the symbolic criterion solely from
    equality of the original unmarked codes. *)
Definition bumped := VLMax (VLSucc (VLParam 0)) (strat_numeral 2).

Lemma single_blind ls : eqv (U 4 (vlevel_eval ls (VLSucc (VLParam 0))))
  (U 4 (vlevel_eval ls bumped)).
Proof.
  unfold bumped. cbn [vlevel_eval strat_numeral].
  destruct (nth 0 ls 0).
  - intros [|s|F t]; cbn; intuition lia.
  - rewrite Nat.max_l by lia. exact (eqv_refl _).
Qed.

Lemma marked_difference :
  ~ link 4 (VLSucc (VLParam 0)) bumped.
Proof.
  intros [eq|[sh _]].
  - discriminate (eq []).
  - specialize (sh [2]). cbn in sh. lia.
Qed.

Theorem symbolic_counterexample E :
  venv_add_induct venv_empty (Elim.decl 0 (strat_numeral 4)) = Some E ->
  ~ VHasType E 1 [] (VSort (VLParam 0)) (VSort bumped).
Proof.
  intro a. rewrite (@sort_types E _ _ (strat_numeral_wf 4) a 1 [] I (VLParam 0) bumped
    (Nat.lt_0_succ 0) (conj (Nat.lt_0_succ 0) I)).
  exact marked_difference.
Qed.

Print Assumptions detects_markers.
Print Assumptions detects_history.
Print Assumptions finite_detection.
Print Assumptions sort_paths.
Print Assumptions sort_types.
Print Assumptions sort_equalities.
Print Assumptions sort_joint.
Print Assumptions single_blind.
Print Assumptions marked_difference.
Print Assumptions symbolic_counterexample.
