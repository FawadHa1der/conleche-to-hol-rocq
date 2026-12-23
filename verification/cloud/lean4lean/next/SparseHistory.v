(** A self-application of a sort tests the selector spectrum three
    levels higher. The soundness argument transports entire judgments,
    including arbitrary constants in the context, via replace_exact. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratClosed Elimination ErasedRank
  Spectrum Unbounded CollapseExact Universal Diagonal SelectorTheory Conservative
  Fragment Overlap TwoBound SparseSound SparseSpectrum SparseCast HighObserver.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition above u := VLSucc (VLSucc (VLSucc u)).

Section History.
Context {E:VEnv} {W:nat} {v:VLevel} (w:vlevel_wf W v)
  (add:venv_add_induct venv_empty (Elim.decl W v) = Some E).
Let wf := VEnvDeclsWF_to_VEnvWF (Elim.step w add).

Lemma finite_interpretation n : bounded_by v n -> interpreted n E.
Proof.
  intros b. destruct (replace_exact w add) as [_ [toD _]].
  intros J G e f A h. exact (sparse_sound
    (E:=replace_rules E W v) (@minimal_rules n W v b) (toD J G e f A h)).
Qed.

Lemma finite_semantics n : ceiling v = Some n -> interpreted n E /\ at_number E n.
Proof.
  intros c. split.
  - apply finite_interpretation. rewrite bound_iff, c. reflexivity.
  - exact (proj2 (finite_exact w add c n) (Nat.le_refl _)).
Qed.

Local Abbreviation prop := (VSort VLZero).
Theorem sort_test_at U G u : VCtxWF E U G -> vlevel_wf U u ->
  (VHasType E U G (VSort u) prop <-> equal_selectors E U (above u)).
Proof.
  intros wg wu. rewrite (@spectrum_exact E W v w add U (above u) wu).
  unfold covers. destruct (ceiling v) as [n|] eqn:c.
  - destruct (finite_semantics c) as [sem sel].
    rewrite (sort_iff wf sem sel u wg). pose proof (bound_iff (above u) n) as eq.
    change (bounded_by (above u) n) with (fragment n (VSort u)) in eq.
    rewrite eq. destruct (ceiling (above u)) as [k|].
    + rewrite Nat.leb_le; tauto.
    + split; [tauto|discriminate].
  - split; [reflexivity|]. intro _h. apply (proj2 (proj2 (collapse_ceiling w add) c _ _ _ _ _ wg)).
    exact (conj wu (conj wu I)).
Qed.

Theorem sort_operator U G u x : VCtxWF E U G -> vlevel_wf U u ->
  (VExprWF E U G (VApp (VSort u) x) <->
    equal_selectors E U (above u) /\ VExprWF E U G x).
Proof.
  intros wg wu. rewrite <- (sort_test_at wg wu).
  destruct (ceiling v) as [n|] eqn:c.
  - destruct (finite_semantics c) as [sem sel].
    rewrite (sort_application_iff wf sem sel u x wg), (sort_iff wf sem sel u wg).
    tauto.
  - pose proof (proj2 (collapse_ceiling w add) c) as all.
    split.
    + intros h. destruct (VExprWF_app_inv wf wg h) as [A [B [_ a]]].
      split; [apply (proj2 (all _ _ _ _ _ wg)); exact (conj wu (conj wu I))|now exists A].
    + intros [_ [A a]]. pose proof (proj1 (all _ _ _ _ _ wg) a) as [l _].
      exists prop. apply (proj2 (all _ _ _ _ _ wg)).
      exact (conj (conj wu l) (conj (conj wu l) I)).
Qed.

Theorem endpoint_exact k :
  VExprWF E 0 [] (endpoint k) <-> at_number E (S (S (S k))).
Proof.
  unfold endpoint. rewrite (@sort_operator 0 [] _ _ I (strat_numeral_wf k)).
  split; [tauto|]. intro s; split; [exact s|]. eexists. now apply VHasType_sort, strat_numeral_wf.
Qed.

Theorem all_endpoints : (forall k, VExprWF E 0 [] (endpoint k)) <-> collapsed E.
Proof.
  split.
  - intro h. apply (collapse_ceiling w add).
    destruct (ceiling v) as [n|] eqn:c; [|reflexivity].
    pose proof (proj1 (finite_exact w add c _) (proj1 (endpoint_exact n) (h n))). lia.
  - intros h k. apply endpoint_exact. exact (two_high wf h _).
Qed.
End History.

(** No special hypothesis on the environment is needed in this direction. *)
Lemma endpoint_typed {E k P} :
  VEnvWF E -> at_number E (S (S (S k))) -> VHasType E 0 [] P (VSort VLZero) ->
  VHasType E 0 [] (endpoint k) P.
Proof.
  intros wf s p. pose proof (@downward E (S (S (S k))) 1 wf ltac:(lia) s) as one.
  pose proof (@prop_self E 0 [] wf (@downward E (S (S (S k))) 3 wf ltac:(lia) s) I) as self.
  pose proof (@below_prop E 0 [] _ k wf s (Nat.le_refl _) I) as a.
  assert (wg:VCtxWF E 0 []) by exact I.
  exact (prop_cast wf one wg self p
    (closed_application wf one wg self a a)).
Qed.

Print Assumptions finite_interpretation.
Print Assumptions finite_semantics.
Print Assumptions sort_test_at.
Print Assumptions sort_operator.
Print Assumptions endpoint_exact.
Print Assumptions all_endpoints.
Print Assumptions endpoint_typed.
