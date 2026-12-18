(** Consequences for actual fuel settings. Count nodes in the source
    expression tree, treating a sort and its level as a single node.
    No term in these inputs contains a large literal or level. *)
From LeanPort Require Import Syntax Checker FuelConfig RuntimeChecker VerifyExpr.
From Joint Require Import EquationsDecision EquationsSynthesis EquationsFast
  EquationsSpeed EquationsTower EquationsBatch EquationsClosed EquationsThreshold.
Import ListNotations Batch Closed FastInference.
Set Implicit Arguments.
Unset Strict Implicit.

Module DefaultFuel.
Fixpoint source_nodes (e : expr) :=
  match e with
  | ELam _ _ a b | EPi _ _ a b | EApp a b => S (source_nodes a + source_nodes b)
  | ELet _ a b c _ => S (source_nodes a + source_nodes b + source_nodes c)
  | EMData a | EProj _ _ a => S (source_nodes a)
  | _ => 1
  end.

Lemma rendered_nodes x : source_nodes (render x) = Squaring.nodes x.
Proof.
  induction x; cbn [render source_nodes Squaring.nodes]; congruence.
Qed.

Theorem source_size k : source_nodes (source k) = 51 + 108*k.
Proof.
  unfold source. rewrite rendered_nodes, linear_size. reflexivity.
Qed.

Theorem config_exact k cfg :
  infer_with_config cfg [] [] empty_context (source (10+k)) =
    if fuel_config_nonzero cfg then
      if Threshold.beta (10+k) + 2 <? fc_rec_depth cfg
      then Accept (expected (10+k)) else Decline OutOfFuel
    else Decline OutOfFuel.
Proof.
  unfold infer_with_config. destruct (fuel_config_nonzero cfg); [apply exact_closed|reflexivity].
Qed.

Theorem runtime_exact k n :
  RuntimeChecker.infer n [] [] empty_context (source (10+k)) =
    if Threshold.beta (10+k) + 2 <? n
    then Accept (expected (10+k)) else Decline OutOfFuel.
Proof. rewrite runtime_infer_refines. apply exact_closed. Qed.

Lemma monotone k j : k <= j -> Tower.tower k <= Tower.tower j.
Proof.
  induction 1 as [|j _ ih]; [reflexivity|].
  change (Tower.tower k <= 2 ^ Tower.tower j).
  assert (h : forall n, n <= 2 ^ n).
  { induction n; [cbn; lia|]. destruct n; [cbn; lia|].
    cbn [Nat.pow] in *. lia. }
  exact (Nat.le_trans _ _ _ ih (h _)).
Qed.

Lemma default_too_small k : fc_rec_depth default_fuel_config <= Tower.tower (10+k).
Proof.
  refine (Nat.le_trans _ _ _ _ (monotone (k:=4) (j:=10+k) ltac:(lia))).
  apply Nat.leb_le. vm_compute. reflexivity.
Qed.

Theorem default_decline k :
  infer_with_config default_fuel_config [] [] empty_context (source (10+k)) =
  Decline OutOfFuel.
Proof.
  rewrite config_exact. destruct (fuel_config_nonzero default_fuel_config); [|reflexivity].
  pose proof (Nat.le_trans _ _ _ (default_too_small k) (Threshold.beta_lower_bound (10+k))) as h.
  destruct (Nat.ltb_spec (Threshold.beta (10+k) + 2) (fc_rec_depth default_fuel_config));
    [lia|reflexivity].
Qed.

(** Uniformly valid counterexamples to a proposed *fixed* depth. *)
Theorem no_fixed_depth n :
  exists e T x A,
    VTrTyping [] venv_empty [] vl_empty e T x A /\
    Checker.infer n [] [] empty_context e = Decline OutOfFuel /\
    (exists m, Checker.infer m [] [] empty_context e = Accept T) /\
    attempt 2 0 [] x = respond A.
Proof.
  exists (source (10+n)), (expected (10+n)), (sample (10+n)), (output (10+n)).
  destruct (closed_gap n) as [h [bad [ok fast]]].
  split; [exact h|]. split.
  - apply bad. pose proof (tower_growth (10+n)). lia.
  - split; [eexists; apply ok; apply Nat.le_refl|exact fast].
Qed.

Example default_instance :
  source_nodes (source 10) = 1131 /\
  VTrTyping [] venv_empty [] vl_empty (source 10) (expected 10) (sample 10) (output 10) /\
  infer_with_config default_fuel_config [] [] empty_context (source 10) = Decline OutOfFuel /\
  fast_synthesize 0 [] (sample 10) = Some (output 10).
Proof.
  split; [rewrite source_size; reflexivity|].
  split; [exact (proj1 (translated 10))|].
  split; [exact (default_decline 0)|vm_compute; reflexivity].
Qed.
Print Assumptions source_size.
Print Assumptions config_exact.
Print Assumptions runtime_exact.
Print Assumptions default_decline.
Print Assumptions no_fixed_depth.
Print Assumptions default_instance.
End DefaultFuel.
