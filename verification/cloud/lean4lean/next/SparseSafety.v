(** Level-indexed tests of preservation. The original fixed endpoint
    becomes typable at motive three. Increasing the level of the two
    inert arguments restores a halting reduction at each finite
    positive motive. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows WeakHead Scope StratChain StratClosed Elimination
  ErasedRank Spectrum Universal Stuck Halting Observe Strategy Scott DiagonalSafety
  HighObserver SparseSpectrum SparseHistory.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section History.
Context {E:VEnv} {W:nat} {v:VLevel} (w:vlevel_wf W v)
  (add:venv_add_induct venv_empty (Elim.decl W v) = Some E).
Let wf := VEnvDeclsWF_to_VEnvWF (Elim.step w add).
Context (pos:safe_target W v = false).
Let one := unsafe_one w add pos.
Context {pat:VPatRel} {R:VExpr -> VExpr -> Prop} (bounds:between E pat R).

Section Run.
Context (k:nat) {t:tm unit} (sc:Arrows.scoped 0 t).

Theorem initial_type P : VHasType E 0 [] P (VSort VLZero) ->
  VHasType E 0 [] (run k t) P.
Proof. exact (expose_typed k wf one (observe_scoped sc)). Qed.

Theorem loses_iff :
  loses E R (run k t) <-> wh_halts t /\ ~ at_number E (S (S (S k))).
Proof.
  split.
  - intros [z [p bad]]. destruct (stage_cases sc (proj2 bounds _ _ p)) as [[u [su ->]]|[h ->]].
    + exfalso. exact (bad _ (expose_typed k wf one su (strat_bottom_typed E 0 []))).
    + split; [exact h|]. intros s. destruct (proj2 (endpoint_exact w add k) s) as [T ty].
      exact (bad _ ty).
  - intros [h neg]. exists (endpoint k). split; [exact (proj2 (reaches k bounds sc) h)|].
    intros T ty. exact (neg (proj1 (endpoint_exact w add k) (ex_intro _ T ty))).
Qed.

Theorem keeps_iff P : VHasType E 0 [] P (VSort VLZero) ->
  (keeps E R P (run k t) <-> (wh_halts t -> at_number E (S (S (S k))))).
Proof.
  intro p. split.
  - intros safe h. apply (endpoint_exact w add k).
    exists P. exact (safe _ (proj2 (reaches k bounds sc) h)).
  - intros high z r. destruct (stage_cases sc (proj2 bounds _ _ r)) as [[u [su ->]]|[h ->]].
    + exact (expose_typed k wf one su p).
    + exact (endpoint_typed wf (high h) p).
Qed.
End Run.

Section Finite.
Context {n:nat} (c:ceiling v = Some n).
Local Abbreviation closed := (@Arrows.scoped unit 0).

Theorem failure_window k t : closed t ->
  (loses E R (run k t) <-> wh_halts t /\ n <= k + 2).
Proof.
  intros sc. rewrite (loses_iff k sc), (finite_exact w add c).
  assert ((~ S (S (S k)) <= n) <-> n <= k + 2) by lia. tauto.
Qed.

Theorem finite_halting t : closed t ->
  (loses E R (run n t) <-> wh_halts t) /\
  (forall P, VHasType E 0 [] P (VSort VLZero) ->
    (keeps E R P (run n t) <-> ~ wh_halts t)).
Proof.
  intro sc. split.
  - rewrite (failure_window n sc). split; [tauto|intros h; split; [assumption|lia]].
  - intros P p. rewrite (keeps_iff n sc p), (finite_exact w add c).
    split; [intros h q; specialize (h q); lia|intros h q; contradiction].
Qed.

Theorem finite_negative d : closed d ->
  ~ recognizes (fun p => keeps E R strat_bottom (index n p)) d.
Proof.
  apply no_negative_recognizer. intros p cp.
  exact (proj2 (finite_halting (t:=Arrows.app p (Scott.code p)) (conj cp (code_closed p)))
    _ (strat_bottom_typed E 0 [])).
Qed.

Theorem finite_classifiers d : closed d ->
  ~ answers Scott.code (fun p => loses E R (index n p)) d /\
  ~ answers Scott.code (fun p => keeps E R strat_bottom (index n p)) d.
Proof.
  intro cd. split.
  - refine (@no_extensional_decider _ _ d cd).
    intros p cp. exact (proj1 (finite_halting (t:=Arrows.app p (Scott.code p)) (conj cp (code_closed p)))).
  - refine (@no_negative_classifier _ _ d cd).
    intros p cp. exact (proj2 (finite_halting (t:=Arrows.app p (Scott.code p)) (conj cp (code_closed p)))
      _ (strat_bottom_typed E 0 [])).
Qed.
End Finite.
End History.

Print Assumptions initial_type.
Print Assumptions loses_iff.
Print Assumptions keeps_iff.
Print Assumptions failure_window.
Print Assumptions finite_halting.
Print Assumptions finite_negative.
Print Assumptions finite_classifiers.
