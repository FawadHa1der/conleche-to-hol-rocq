(** Evaluation of closed proposition towers by both inference lanes
    of ConLeche's executable replacement core. We peel only as many outer
    fuel constructors as the operation actually needs. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From ConLeche Require Import Syntax LevelCompare BlockInstall CoreLiterals
  CoreReduction CoreInference CoreDefEq CoreKnot.
From Joint Require Import NestClassKernel.
Import BlockInstallation CoreReduction CoreKnot.
Unset Implicit Arguments.

Fixpoint tau n :=
  match n with
  | 0 => LIMax (LSucc LZero) LZero
  | S k => LIMax (tau k) (tau k)
  end.

Lemma tau_zero n : Level_simplify (tau n) = LZero.
Proof.
  induction n; [reflexivity|]. cbn [tau Level_simplify]. now rewrite IHn.
Qed.

Lemma tau_succ n : UniverseCompare.isEquiv (LSucc (tau n)) LZero = Some false.
Proof.
  unfold UniverseCompare.isEquiv, UniverseCompare.leq.
  cbn [Level_simplify]. rewrite tau_zero. reflexivity.
Qed.

Lemma tower_inst n v d : instantiate1 (tower n) v d = tower n.
Proof.
  revert d. induction n as [|n ih]; intro d; [reflexivity|].
  rewrite tower_step. cbn [instantiate1]. now rewrite !ih.
Qed.

Lemma tower_abstract n d k : abstract1 (tower n) d k = tower n.
Proof.
  revert k. induction n as [|n ih]; intro k; [reflexivity|].
  rewrite tower_step. cbn [abstract1]. now rewrite !ih.
Qed.

Definition knot mode k := pureKnot mode k.

Lemma whnf_pi mode k D d a b :
  2 <= k -> whnf (knot mode k) D d (EForall a b) = ret (EForall a b).
Proof. destruct k as [|[|k]]; [lia|lia|reflexivity]. Qed.

Lemma whnf_sort mode k D d u :
  2 <= k -> whnf (knot mode k) D d (ESort u) = ret (ESort u).
Proof. destruct k as [|[|k]]; [lia|lia|reflexivity]. Qed.

Lemma ensure_sort mode k D d u :
  2 <= k -> ensureSort (knot mode k) D d (ESort u) = ret u.
Proof. destruct k as [|[|k]]; [lia|lia|reflexivity]. Qed.

Lemma infer_bvar mode k D d ty :
  1 <= k -> infer (knot mode k) D (S d) (EFVar d ty) = ret ty.
Proof.
  destruct k; [lia|]. intros _.
  change ((if d <? S d then ret ty else fail Invalid FreeVariable) = ret ty).
  now rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r _)).
Qed.

Definition lane (full : bool) r := if full then infer r else inferIO r.

Lemma lane_pi full mode k D d a b :
  lane full (knot mode (S k)) D d (EForall a b) =
  (ty <- lane full (knot mode k) D d a ;;
   u <- ensureSort (knot mode k) D d ty ;;
   bt <- lane full (knot mode k) D (S d) (instantiate1 b (EFVar d a) 0) ;;
   v <- ensureSort (knot mode k) D (S d) bt ;;
   ret (ESort (LIMax u v))).
Proof. destruct full; reflexivity. Qed.

Lemma lane_base full mode k D d ty :
  1 <= k -> lane full (knot mode k) D (S d) (EFVar d ty) = ret ty.
Proof.
  destruct k; [lia|]. intros _.
  destruct full; change ((if d <? S d then ret ty else fail Invalid FreeVariable) = ret ty);
  now rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r _)).
Qed.

Lemma lane_sort full mode k D d u :
  1 <= k -> lane full (knot mode k) D d (ESort u) = ret (ESort (LSucc u)).
Proof. destruct k; [lia|]. intro h. destruct full; reflexivity. Qed.

Lemma tower_bottom full mode k D d :
  3 <= k -> lane full (knot mode k) D d (tower 0) = ret (ESort (tau 0)).
Proof.
  destruct k; [lia|]. intro le.
  change (tower 0) with (EForall (ESort LZero) (EBVar 0)).
  rewrite lane_pi. change (instantiate1 (EBVar 0) (EFVar d (ESort LZero)) 0)
    with (EFVar d (ESort LZero)).
  rewrite lane_sort, lane_base by lia. cbn [bind ret].
  rewrite ensure_sort by lia. cbn [bind ret]. rewrite ensure_sort by lia. reflexivity.
Qed.

Theorem infer_tower full mode k D d n :
  n+3 <= k -> lane full (knot mode k) D d (tower n) = ret (ESort (tau n)).
Proof.
  revert k d. induction n as [|n ih]; intros k d le; [apply tower_bottom; lia|].
  destruct k; [lia|]. rewrite tower_step, lane_pi, tower_inst.
  rewrite !ih by lia. cbn [bind ret]. rewrite !ensure_sort by lia. reflexivity.
Qed.

Lemma lane_lam mode k D d a b :
  infer (knot mode (S k)) D d (ELam a b) =
  (bind (bind (lane true (knot mode k) D d a)
    (fun ty => bind (ensureSort (knot mode k) D d ty) (fun _ => ret tt)))
    (fun _ => bind (lane true (knot mode k) D (S d) (instantiate1 b (EFVar d a) 0))
      (fun t => ret (EForall a (abstract1 t d 0))))).
Proof. reflexivity. Qed.

Lemma tower_arg mode k D d n :
  n+4 <= k -> infer (knot mode k) D d (arg n) = ret (tower (S n)).
Proof.
  destruct k; [lia|]. intro le. unfold arg. rewrite lane_lam.
  change (instantiate1 (EBVar 0) (EFVar d (tower n)) 0) with (EFVar d (tower n)).
  rewrite infer_tower, lane_base by lia.
  cbn [bind ret]. rewrite ensure_sort by lia. cbn [bind ret].
  now rewrite tower_abstract, tower_step.
Qed.

Lemma tower_fn mode k D d m :
  m+5 <= k -> infer (knot mode k) D d (fn m) =
    ret (EForall (tower (S m)) (ESort (tau 0))).
Proof.
  destruct k; [lia|]. intro le. unfold fn. rewrite lane_lam, tower_inst.
  rewrite !infer_tower by lia. cbn [bind ret]. rewrite ensure_sort by lia. reflexivity.
Qed.

Print Assumptions infer_tower.
Print Assumptions tower_arg.
Print Assumptions tower_fn.
