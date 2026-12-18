(** Same closed term and identical uniform configuration, tested with
    the unmodified hash-consing checker. Start from empty tables, derive
    readiness from the empty environment, and compare erased output. *)
From LeanPort Require Import Syntax Checker FuelConfig CachedChecker VerifyExpr.
From Joint Require Import EquationsDecision EquationsSynthesis EquationsFast
  EquationsSpeed EquationsTower EquationsBatch EquationsClosed
  EquationsThreshold EquationsDefault.
Import ListNotations Closed.

Module CachedTrial.
Definition cached n e : result expr :=
  let nr := core_nat_ready [] in
  let sr := core_string_ready [] in
  let br := core_bool_ready [] in
  let checker := c_checker (fun x => find_decl x []) (uniform_fuel_config n) [] nr sr br [] in
  let '(ce, hc) := hc_of_expr nr sr e empty_hc_store in
  bind (fst (cm_infer checker empty_c_context ce (initial_checker_state hc)))
       (fun t => Accept (c_erase t)).

Theorem cached_first :
  (forall n, n < 6 -> cached n (source 10) = Decline OutOfFuel) /\
  cached 6 (source 10) = Accept (expected 10).
Proof.
  split.
  - intros n le. assert (h : In n [0;1;2;3;4;5]) by (cbn; lia).
    clear le. cbn in h. repeat destruct h as [<-|h]; [vm_compute; reflexivity..|contradiction].
  - vm_compute. reflexivity.
Qed.

Theorem same_uniform_configuration :
  let cfg := uniform_fuel_config 6 in
  VTrTyping [] venv_empty [] vl_empty (source 10) (expected 10) (sample 10) (output 10) /\
  infer_with_config cfg [] [] empty_context (source 10) = Decline OutOfFuel /\
  cached 6 (source 10) = Accept (expected 10).
Proof.
  intro cfg. split; [exact (proj1 (translated 10))|].
  split; [|exact (proj2 cached_first)].
  unfold cfg. rewrite infer_uniform_config_eq.
  destruct (closed_gap 0) as [_ [decline _]].
  apply decline. pose proof (tower_growth 10). change (6 <= Tower.tower 10 + 2). lia.
Qed.

Theorem distinct_acceptance :
  cached 6 (source 10) = Accept (expected 10) /\
  (forall n, n <= Tower.tower 10 + 2 ->
    Checker.infer n [] [] empty_context (source 10) = Decline OutOfFuel) /\
  (forall n, Threshold.beta 10 + 3 <= n ->
    Checker.infer n [] [] empty_context (source 10) = Accept (expected 10)).
Proof.
  destruct (closed_gap 0) as [_ [decline [accept _]]].
  exact (conj (proj2 cached_first) (conj decline accept)).
Qed.
End CachedTrial.
Print Assumptions CachedTrial.cached_first.
Print Assumptions CachedTrial.same_uniform_configuration.
Print Assumptions CachedTrial.distinct_acceptance.
