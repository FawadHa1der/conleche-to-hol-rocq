(** The two head mismatch cases in tower comparison. In particular,
    the code reaches the structural-unit and proof-irrelevance checks.
    Both need infer-only type information even on a failed comparison. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From ConLeche Require Import Syntax LevelCompare BlockInstall CoreLiterals
  CoreReduction CoreInference CoreCertificates MajorPreparation CoreDefEq CoreKnot.
From Joint Require Import NestClassKernel NestClassTower.
Import BlockInstallation CoreReduction CoreCertificates CoreDefEq.
Unset Implicit Arguments.

Lemma lazy_left mode r D d A B k :
  lazyDeltaReduction mode r D d (S k) (ESort LZero) (EForall A B) =
  ret (Stuck (ESort LZero) (EForall A B)).
Proof.
  cbn [lazyDeltaReduction]. destruct (eager mode), (hasFvar (EForall A B)); reflexivity.
Qed.

Lemma lazy_right mode r D d A B k :
  lazyDeltaReduction mode r D d (S k) (EForall A B) (ESort LZero) =
  ret (Stuck (EForall A B) (ESort LZero)).
Proof.
  cbn [lazyDeltaReduction]. destruct (eager mode), (hasFvar (EForall A B)); reflexivity.
Qed.

Lemma fuel_positive : 0 < defeqLoopFuel.
Proof. unfold defeqLoopFuel. apply Nat.neq_0_lt_0, Nat.pow_nonzero. discriminate. Qed.

Lemma delta_step mode r D d a b : lazyDeltaReduction mode r D d defeqLoopFuel a b =
  lazyDeltaReduction mode r D d (S (Nat.pred defeqLoopFuel)) a b.
Proof.
  assert (h : S (Nat.pred defeqLoopFuel) = defeqLoopFuel).
  { exact (Nat.succ_pred_pos defeqLoopFuel fuel_positive). }
  now rewrite h.
Qed.

Lemma defeq_step mode k D d a b :
  defeq (knot mode (S k)) D d a b = defeqBody mode (knot mode k) D d a b.
Proof. reflexivity. Qed.

Lemma mixed_left mode k D d A B :
  defeq (knot mode (S (S k))) D d (ESort LZero) (EForall A B) =
    stuckIrrel (knot mode (S k)) D d (ESort LZero) (EForall A B).
Proof. rewrite defeq_step. unfold defeqBody.
  change (whnfCore (knot mode (S k)) true D d (ESort LZero)) with (ret (ESort LZero)).
  change (whnfCore (knot mode (S k)) true D d (EForall A B)) with (ret (EForall A B)).
  cbn [bind ret isBoolTrue CoreLiterals.eqExpr quickDefEq propIrrel]. rewrite delta_step, lazy_left. reflexivity. Qed.

Lemma mixed_right mode k D d A B :
  defeq (knot mode (S (S k))) D d (EForall A B) (ESort LZero) =
    stuckIrrel (knot mode (S k)) D d (EForall A B) (ESort LZero).
Proof. rewrite defeq_step. unfold defeqBody.
  change (whnfCore (knot mode (S k)) true D d (ESort LZero)) with (ret (ESort LZero)).
  change (whnfCore (knot mode (S k)) true D d (EForall A B)) with (ret (EForall A B)).
  cbn [bind ret isBoolTrue CoreLiterals.eqExpr quickDefEq propIrrel]. rewrite delta_step, lazy_right. reflexivity. Qed.

Lemma proof_step r D d a b :
  CoreCertificates.proofIrrel r D d a b =
  (ta <- inferIO r D d a ;;
   tta <- inferIO r D d ta ;;
   sa <- whnf r D d tta ;;
   match sa with
   | ESort u =>
     oka <- liftFueled UniverseMismatch (UniverseCompare.isEquiv u LZero) ;;
     tb <- inferIO r D d b ;;
     ttb <- inferIO r D d tb ;;
     sb <- whnf r D d ttb ;;
     match sb with
     | ESort v => okb <- liftFueled UniverseMismatch (UniverseCompare.isEquiv v LZero) ;;
                  ret (andb oka okb)
     | _ => ret false end
   | _ => ret false end).
Proof. reflexivity. Qed.

Local Opaque knot.

Lemma reject_stuck mode k D d a b u v :
  2 <= k -> etaCtorShape D a = false -> etaCtorShape D b = false ->
  lane false (knot mode k) D d a = ret (ESort u) ->
  lane false (knot mode k) D d b = ret (ESort v) ->
  UniverseCompare.isEquiv (LSucc u) LZero = Some false ->
  UniverseCompare.isEquiv (LSucc v) LZero = Some false ->
  stuckIrrel (knot mode k) D d a b = ret false.
Proof.
  intros le ea eb ha hb hu hv. unfold stuckIrrel.
  rewrite !no_eta_inference_before_shape by assumption.
  cbn [bind ret]. unfold structUnitCert.
  rewrite proof_step. unfold lane in ha, hb.
  rewrite ha. cbn [bind ret].
  pose proof (lane_sort false mode k D d u ltac:(lia)) as a'.
  pose proof (lane_sort false mode k D d v ltac:(lia)) as b'.
  unfold lane in a', b'. rewrite a', whnf_sort by lia. cbn [bind ret].
  rewrite whnf_sort by lia. cbn [bind ret]. rewrite hu.
  cbn [bind ret liftFueled unwrap]. rewrite hb.
  cbn [bind ret]. rewrite b'. cbn [bind ret]. rewrite whnf_sort by lia.
  cbn [bind ret]. rewrite whnf_sort by lia. cbn [bind ret]. now rewrite hv.
Qed.

Local Transparent knot.

Lemma eta_tower D n : etaCtorShape D (tower n) = false.
Proof. destruct n; reflexivity. Qed.

Lemma reject_left mode k D d n :
  n+4 <= k -> defeq (knot mode k) D d (ESort LZero) (tower n) = ret false.
Proof.
  destruct k as [|[|k]]; [lia|lia|]. intro le.
  assert (h : defeq (knot mode (S (S k))) D d (ESort LZero) (tower n) =
    stuckIrrel (knot mode (S k)) D d (ESort LZero) (tower n)).
  { destruct n; apply mixed_left. }
  rewrite h. eapply reject_stuck with (u := LSucc LZero) (v := tau n).
  - lia.
  - reflexivity.
  - apply eta_tower.
  - apply lane_sort. lia.
  - apply infer_tower. lia.
  - reflexivity.
  - apply tau_succ.
Qed.

Lemma reject_right mode k D d n :
  n+4 <= k -> defeq (knot mode k) D d (tower n) (ESort LZero) = ret false.
Proof.
  destruct k as [|[|k]]; [lia|lia|]. intro le.
  assert (h : defeq (knot mode (S (S k))) D d (tower n) (ESort LZero) =
    stuckIrrel (knot mode (S k)) D d (tower n) (ESort LZero)).
  { destruct n; apply mixed_right. }
  rewrite h. eapply reject_stuck with (u := tau n) (v := LSucc LZero).
  - lia.
  - apply eta_tower.
  - reflexivity.
  - apply infer_tower. lia.
  - apply lane_sort. lia.
  - apply tau_succ.
  - reflexivity.
Qed.

Print Assumptions reject_left.
Print Assumptions reject_right.
