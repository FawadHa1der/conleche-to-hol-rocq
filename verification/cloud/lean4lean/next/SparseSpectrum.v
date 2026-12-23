(** The selector theory of the two-constructor example is completely
    ordered by the finite ceiling of the motive, with an unbounded
    ceiling at the top. The ordering concerns ordinary judgments
    without constants when the signatures themselves differ. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import StratClosed Elimination GenericRank ErasedRank
  Spectrum Unbounded Universal SelectorTheory Conservative TwoBound
  SafeBeta Escape Preservation SparseSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** Query whether target v covers a selector test at u. Each test
    can use its own instantiation of v. *)
Definition covers v u :=
  match ceiling v, ceiling u with
  | None, _ => true
  | Some _, None => false
  | Some n, Some k => Nat.leb k n
  end.

Theorem covers_spec v u : covers v u = true <->
  forall ls, exists ks, vlevel_eval ls u <= vlevel_eval ks v.
Proof.
  unfold covers. pose proof (ceiling_spec v) as V. pose proof (ceiling_spec u) as H.
  destruct (ceiling v) as [n|].
  - destruct (ceiling u) as [k|].
    + rewrite Nat.leb_le. split.
      * intros le ls. exists []. now rewrite H, V.
      * intro le. destruct (le []) as [js j]. now rewrite H, V in j.
    + split; [discriminate|]. intro p. destruct (H (S n)) as [ls h].
      destruct (p ls) as [ks r]. rewrite V in r; lia.
  - split; [intros _ ls; apply V|reflexivity].
Qed.

Section History.
Context {E:VEnv} {W:nat} {v:VLevel} (w:vlevel_wf W v)
  (add:venv_add_induct venv_empty (Elim.decl W v) = Some E).
Let wf := VEnvDeclsWF_to_VEnvWF (Elim.step w add).

Theorem finite_upper n k : bounded_by v n -> at_number E k -> k <= n.
Proof.
  intros b q. exact (minimal_upper w b (proj1 (same_spectrum w add (strat_numeral_wf k)) q)).
Qed.

Theorem finite_exact n : ceiling v = Some n ->
  forall k, at_number E k <-> k <= n.
Proof.
  intros c k. pose proof (history_spectrum w add) as s.
  rewrite c in s. split.
  - apply finite_upper. rewrite bound_iff, c. reflexivity.
  - intros le. exact (@downward E n k wf le s).
Qed.

Theorem collapse_ceiling : collapsed E <-> ceiling v = None.
Proof.
  split; [|intro h; exact (unbounded_recursor w (proj1 (ceiling_none v) h) add)].
  intro h. destruct (ceiling v) as [n|] eqn:c; [|reflexivity].
  pose proof (proj1 (finite_exact c (S n)) (two_high wf h (S n))). lia.
Qed.

Theorem collapse_exact : collapsed E <-> unbounded v.
Proof. rewrite collapse_ceiling. apply ceiling_none. Qed.

Theorem spectrum_exact U u : vlevel_wf U u ->
  (equal_selectors E U u <-> covers v u = true).
Proof.
  intro wu. rewrite (selector_spectrum wf wu). unfold covers.
  destruct (ceiling v) as [n|] eqn:c.
  - destruct (ceiling u) as [k|].
    + rewrite (finite_exact c), Nat.leb_le. reflexivity.
    + rewrite collapse_ceiling, c. split; discriminate.
  - pose proof (proj2 collapse_ceiling c) as all.
    destruct (ceiling u); split; intro; try reflexivity; [apply (two_high wf all)|assumption].
Qed.

Theorem pure_order F U u : vlevel_wf U u ->
  venv_add_induct venv_empty (Elim.decl U u) = Some F ->
  (PureInclusion F E <-> covers v u = true).
Proof.
  intros wu add'. rewrite (pure_test wu add' wf). exact (spectrum_exact wu).
Qed.

Theorem preservation_decision :
  HeadPreserves E <-> ceiling v = Some 0 \/ ceiling v = None.
Proof.
  rewrite (preservation_boundary w add), collapse_ceiling.
  pose proof (ceiling_spec v) as s. destruct (ceiling v) as [n|]; [|tauto].
  unfold safe_target. rewrite s, Nat.eqb_eq. split; intros [h|h]; try discriminate; left; congruence.
Qed.

Theorem parallel_decision :
  ParallelSound E <-> ceiling v = Some 0 \/ ceiling v = None.
Proof.
  rewrite (parallel_exact_test w add), <- (head_exact_test w add).
  exact preservation_decision.
Qed.
End History.

Theorem all_finite_histories n :
  exists E, VEnvDeclsWF [VDInduct (Elim.decl 0 (strat_numeral n))] E /\
    ~ collapsed E /\ (forall k, at_number E k <-> k <= n) /\
    (0 < n -> universal_programs E /\ ~ HeadPreserves E).
Proof.
  pose proof (strat_numeral_wf n) as w.
  destruct (exists_addInduct (Elim.declaration_wf w)) as [E a].
  assert (c:ceiling (strat_numeral n) = Some n)
    by (apply ceiling_some; apply vlevel_equiv_refl).
  exists E. split; [exact (Elim.step w a)|]. split.
  - rewrite (collapse_ceiling w a), c. discriminate.
  - split; [exact (finite_exact w a c)|].
    intros pos. split.
    + apply (proj2 (universal_exact w a)). unfold safe_target.
      rewrite strat_numeral_eval. apply Nat.eqb_neq; lia.
    + rewrite (preservation_decision w a), c. intros [e|e]; [injection e; lia|discriminate].
Qed.

Print Assumptions covers_spec.
Print Assumptions finite_upper.
Print Assumptions finite_exact.
Print Assumptions collapse_ceiling.
Print Assumptions collapse_exact.
Print Assumptions spectrum_exact.
Print Assumptions pure_order.
Print Assumptions preservation_decision.
Print Assumptions parallel_decision.
Print Assumptions all_finite_histories.
