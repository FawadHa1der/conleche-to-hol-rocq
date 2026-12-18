(** Exact fuel threshold, including all smaller fuels.

    Checking the function forces m+5 units of argument-independent
    recursion. When n > m, checking the argument alone forces only n+4.
    On the last missing unit the tower mismatch falls through to the
    structural and proof certificates. Their infer-only call is precisely
    the missing unit. A smaller budget produces an internal error, never
    a negative comparison verdict. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From ConLeche Require Import Syntax BlockInstall CoreLiterals CoreReduction
  CoreInference CoreCertificates CoreDefEq CoreKnot.
From Joint Require Import SepBridge NestClassKernel NestClassTower NestClassMismatch
  NestClassKnot.
Import ListNotations BlockInstallation CoreReduction CoreDefEq CoreCertificates.
Unset Implicit Arguments.
Local Abbreviation out := (fail Internal CoreWhnfLoopFuel).

Lemma tower_short full mode k D d n :
  k < n+3 -> lane full (knot mode k) D d (tower n) = out.
Proof.
  revert k d. induction n as [|n ih]; intros k d lt.
  - destruct k as [|[|[|k]]]; [| | |lia]; destruct full; reflexivity.
  - destruct k as [|k]; [destruct full; reflexivity|].
    rewrite tower_step, lane_pi, ih by lia. reflexivity.
Qed.

Lemma fn_short mode k D d m :
  k < m+5 -> infer (knot mode k) D d (fn m) = out.
Proof.
  destruct k; [reflexivity|]. intro lt. unfold fn.
  rewrite lane_lam, tower_short by lia. reflexivity.
Qed.

Lemma arg_short mode k D d n :
  k < n+4 -> infer (knot mode k) D d (arg n) = out.
Proof.
  destruct k; [reflexivity|]. intro lt. unfold arg.
  rewrite lane_lam, tower_short by lia. reflexivity.
Qed.

Local Opaque knot.

Lemma short_pi mode k D d a b c e :
  defeq (knot mode k) D d a c = out -> a <> c ->
  defeq (knot mode (S k)) D d (EForall a b) (EForall c e) = out.
Proof.
  intros eq ne. rewrite defeq_step. unfold defeqBody, quickDefEq.
  destruct (CoreLiterals.eqExpr (EForall a b) (EForall c e)) eqn:h.
  - apply CoreLiterals.eqExpr_true in h. congruence.
  - cbn [bind ret isBoolTrue]. rewrite eq. reflexivity.
Qed.

Lemma last_mixed mode k D d n :
  k = n+3 -> defeq (knot mode k) D d (tower n) (ESort LZero) = out.
Proof.
  destruct k as [|[|k]]; [lia|lia|]. intro le.
  assert (h : defeq (knot mode (S (S k))) D d (tower n) (ESort LZero) =
    stuckIrrel (knot mode (S k)) D d (tower n) (ESort LZero)).
  { destruct n; apply mixed_right. }
  rewrite h. unfold stuckIrrel.
  rewrite !no_eta_inference_before_shape by (try apply eta_tower; reflexivity).
  cbn [bind ret]. unfold structUnitCert.
  pose proof (tower_short false mode (S k) D d n ltac:(lia)) as miss.
  unfold lane in miss. rewrite miss. reflexivity.
Qed.

Lemma last_tower mode k D d n m :
  m < n -> k = n+3 ->
  defeq (knot mode k) D d (tower n) (tower m) = out.
Proof.
  revert k m. induction n as [|n ih]; intros [|k] [|m] lt le; try lia.
  - rewrite tower_step. change (tower 0) with (EForall (ESort LZero) (EBVar 0)).
    apply short_pi; [apply last_mixed; lia|].
    intro eq. exact (tower_not_sort n (eq_sym eq)).
  - rewrite !tower_step. apply short_pi; [apply ih; lia|].
    intro h. pose proof (tower_inj _ _ h). lia.
Qed.

Local Transparent knot.

Lemma gate_short mode k D d n m :
  k < Nat.max n m + 6 -> infer (knot mode k) D d (toCon (gate n m)) = out.
Proof.
  destruct k; [reflexivity|]. intro lt. rewrite gate_shape, lane_app.
  unfold CoreInference.inferBody, CoreInference.body.
  destruct (Nat.lt_ge_cases k (m+5)) as [small|enough].
  - rewrite fn_short by lia. reflexivity.
  - rewrite tower_fn by lia. cbn [bind ret]. rewrite whnf_pi by lia.
    cbn [bind ret]. destruct (Nat.lt_ge_cases k (n+4)) as [small|enough'].
    + rewrite arg_short by lia. reflexivity.
    + rewrite tower_arg by lia. cbn [bind ret].
      unfold CoreInference.defeqArg. change (CoreInference.isEagerReduce (arg n)) with false.
      cbn [bind ret]. rewrite last_tower by lia. reflexivity.
Qed.

Lemma query_short mode k D n m :
  k < Nat.max n m + 7 -> infer (knot mode k) D 0 (toCon (query n m)) = out.
Proof.
  destruct k; [reflexivity|]. intro lt.
  change (toCon (query n m)) with (ELam (toCon (gate n m)) (EBVar 0)).
  rewrite lane_lam. unfold lane. rewrite gate_short by lia. reflexivity.
Qed.

Theorem query_cost mode k D n m :
  infer (CoreKnot.pureKnot mode k) D 0 (toCon (query n m)) =
    if k <? Nat.max n m + 7 then out else
    if n =? m then ret (expected n m) else fail Invalid ParameterMismatch.
Proof.
  destruct (Nat.ltb_spec k (Nat.max n m+7)).
  - now apply query_short.
  - now apply knot_query.
Qed.

Theorem query_core mode D n m :
  infer (CoreKnot.core mode) D 0 (toCon (query n m)) =
    if CoreKnot.checkFuel <? Nat.max n m + 7 then out else
    if n =? m then ret (expected n m) else fail Invalid ParameterMismatch.
Proof. exact (query_cost mode CoreKnot.checkFuel D n m). Qed.

Print Assumptions query_short.
Print Assumptions query_cost.
Print Assumptions query_core.
