(** External source-language tests on a concrete family of inputs.
    A classifier receives Scott syntax for the source index p, with the
    transformation to the target fixed in the problem statement. *)
From Stdlib Require Import List Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Scope StratChain Elimination
  Observe Stuck Halting Compatible Strategy Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation closed := (@Arrows.scoped unit 0).
Definition instance p := check_run (app p (code p)).

(** The ordinary source halting problem and the diagonal problem
    reduce to each other by explicit operations preserving closure. *)
Definition ignore_input (t:tm unit) := lam tt t.

Theorem constant_index t : closed t ->
  closed (ignore_input t) /\ (K (ignore_input t) <-> wh_halts t).
Proof.
  intro ct. split; [now apply CBN.weaken|].
  unfold K, diagonal, ignore_input. rewrite (wh_iff (wh_beta t _)).
  now rewrite (@CBN.sub_closed t 0 _ ct).
Qed.

(** The complement cannot even be recognized by halting on the code.
    Supplying the putative recognizer with its own syntax suffices. *)
Definition recognizes (P:tm unit -> Prop) (d:tm unit) :=
  forall p, closed p -> (wh_halts (app d (code p)) <-> P p).

Theorem no_negative_recognizer P :
  (forall p, closed p -> (P p <-> ~ K p)) ->
  forall d, closed d -> ~ recognizes P d.
Proof.
  intros eq d cd h. pose proof (iff_trans (h d cd) (eq d cd)) as contra.
  change (K d <-> ~ K d) in contra.
  assert (no : ~ K d) by (intro k; exact (proj1 contra k k)).
  exact (no (proj2 contra no)).
Qed.

(** The negative classifier could have a weaker interface than literal
    booleans. On the fixed pair I, Omega its two answers must still
    select terminating and diverging computations, respectively. *)
Definition accept_safe d := lam tt (test d (var 0) identity omega).

Theorem no_negative_classifier P :
  (forall p, closed p -> (P p <-> ~ K p)) ->
  forall d, closed d -> ~ answers code P d.
Proof.
  intros eq d cd h.
  assert (sc : closed (accept_safe d)).
  { split; [split; [split; [now apply CBN.weaken|apply le_n]|cbn; lia]|cbn; lia]. }
  destruct (h _ sc identity omega ltac:(cbn; lia) ltac:(cbn; lia)) as [yes no].
  pose proof (eq _ sc) as law.
  assert (beta : K (accept_safe d) <-> wh_halts (test d (code (accept_safe d)) identity omega)).
  { unfold K, diagonal, accept_safe. rewrite (wh_iff (wh_beta _ _)).
    unfold test. cbn [sub Nat.eqb]. now rewrite (@CBN.sub_closed d 0 _ cd). }
  assert (reject : ~ K (accept_safe d)).
  { intro k. apply omega_never.
    exact (proj1 (no (fun p => proj1 law p k)) (proj1 beta k)). }
  exact (reject (proj2 beta (proj2 (yes (proj2 law reject)) identity_halts))).
Qed.

Section Classifiers.
Context {E:VEnv} {U:nat} {v:VLevel} (w:vlevel_wf U v)
  (add:venv_add_induct venv_empty (Elim.decl U v) = Some E)
  (ev:vlevel_equiv v (VLSucc VLZero))
  {pat:VPatRel} {R:VExpr -> VExpr -> Prop} (bounds:between E pat R).

Theorem index_reduction p : closed p ->
  (forall P, VHasType E 0 [] P (VSort VLZero) -> VHasType E 0 [] (instance p) P) /\
  (R (instance p) stuck <-> K p) /\ (loses E R (instance p) <-> K p) /\
  (keeps E R strat_bottom (instance p) <-> ~ K p).
Proof.
  intro cp. assert (c : closed (app p (code p))) by exact (conj cp (code_closed p)).
  split; [intros P ty; exact (run_typed w add ev c ty)|].
  split; [exact (hits_fixed bounds c)|].
  split; [exact (loses_exact w add ev bounds c)|].
  exact (keeps_exact w add ev bounds c (strat_bottom_typed E 0 [])).
Qed.

Theorem no_failure_classifier d : closed d ->
  ~ answers code (fun p => loses E R (instance p)) d.
Proof.
  refine (@no_extensional_decider _ _ d).
  intros p cp. exact (proj1 (proj2 (proj2 (index_reduction cp)))).
Qed.

Theorem no_safety_classifier d : closed d ->
  ~ answers code (fun p => keeps E R strat_bottom (instance p)) d.
Proof.
  refine (@no_negative_classifier _ _ d).
  intros p cp. exact (proj2 (proj2 (proj2 (index_reduction cp)))).
Qed.

Theorem no_safety_recognizer d : closed d ->
  ~ recognizes (fun p => keeps E R strat_bottom (instance p)) d.
Proof.
  refine (@no_negative_recognizer _ _ d).
  intros p cp. exact (proj2 (proj2 (proj2 (index_reduction cp)))).
Qed.
End Classifiers.

Print Assumptions constant_index.
Print Assumptions no_negative_recognizer.
Print Assumptions no_negative_classifier.
Print Assumptions index_reduction.
Print Assumptions no_failure_classifier.
Print Assumptions no_safety_classifier.
Print Assumptions no_safety_recognizer.
