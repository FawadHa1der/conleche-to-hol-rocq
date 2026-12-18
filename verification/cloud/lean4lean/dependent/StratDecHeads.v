(** One weak-head comparison step. The rules for products compare
    syntactic types at possibly different levels. The rules for
    lambdas compare their bodies in a common telescope. *)
From Joint Require Import StratDecSpec StratDecLevel StratDecSpine
  StrengthDecPi StrengthDecLam StrengthPairs.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Definition runHeads n (c : CompareAt) G x y : option bool :=
  match x, y with
  | VSort u, VSort v => Some (strat_levelb u v)
  | VSort _, _ | _, VSort _ => Some false
  | VForallE A B, VForallE C D =>
    optAnd (optAnd (same_sort n G A C) (c G A C))
           (optAnd (same_sort n (A :: G) B D) (c (A :: G) B D))
  | VForallE _ _, _ | _, VForallE _ _ => Some false
  | VLam A b, VLam _ d => c (A :: G) b d
  | VLam A b, _ => c (A :: G) b (fresh_apply y)
  | _, VLam C d => c (C :: G) (fresh_apply x) d
  | _, _ => compareSpines c G x y
  end.

Lemma settle_sort {U G u v T} :
  VCtxWF E U G -> VHasType E U G (VSort u) T -> VHasType E U G (VSort v) T ->
  Settles (fun _ => Some (strat_levelb u v)) (VIsDefEqU E U G (VSort u) (VSort v)).
Proof.
  intros wg tx ty. exists (strat_levelb u v), 0. split; [reflexivity|].
  rewrite strat_levelb_iff. split.
  - intro eq. eexists. exact (@VDF_sortDF E U G u v (VIsDefEq_sort_inv_l tx)
      (VIsDefEq_sort_inv_l ty) eq).
  - intro eq. destruct (inspected_sort wg eq (i_sort U G u 0)) as [w [sw h]].
    injection sw as ->. exact h.
Qed.

Theorem settle_heads {c k U G x y T d e u} :
  Success c k -> d+e <= k ->
  VCtxWF E U G -> VHasType E U G x T -> VHasType E U G y T ->
  VHasType E U G T (VSort u) -> ~ vlevel_equiv u VLZero ->
  Inspect U G x d -> Inspect U G y e ->
  Settles (fun n => runHeads n (c n) G x y) (VIsDefEqU E U G x y).
Proof.
  intros ih le wg tx ty ht pos left right.
  pose proof left as l. pose proof right as r.
  destruct left as [p d|A B i na nb|A b i na nb|x i d nx di vi];
    destruct right as [q e|C D j nc nd|C b' j nc nd|y j e ny ej vj].
  - exact (settle_sort wg tx ty).
  - apply settles_false. intro eq.
    destruct (inspected_sort wg (VIsDefEqU_symm eq) r) as [? [bad _]]. discriminate.
  - apply settles_false. intro eq.
    destruct (inspected_sort wg (VIsDefEqU_symm eq) r) as [? [bad _]]. discriminate.
  - destruct ny; apply settles_false; intro eq;
      destruct (inspected_sort wg (VIsDefEqU_symm eq) r) as [? [bad _]]; discriminate.
  - apply settles_false. intro eq.
    destruct (inspected_sort wg eq l) as [? [bad _]]. discriminate.
  - exact (settle_pi ih le wg tx ty na nb nc nd).
  - apply settles_false. intro eq.
    destruct (inspected_pi wg (VIsDefEqU_symm eq) r) as [? [? bad]]. discriminate.
  - destruct ny; apply settles_false; intro eq;
      destruct (inspected_pi wg (VIsDefEqU_symm eq) r) as [? [? bad]]; discriminate.
  - apply settles_false. intro eq.
    destruct (inspected_sort wg eq l) as [? [bad _]]. discriminate.
  - apply settles_false. intro eq.
    destruct (inspected_pi wg eq l) as [? [? bad]]. discriminate.
  - exact (settle_lam ih le wg tx ty na nb nc nd).
  - pose proof (settle_eta_l (i:=i) (j:=j) ih ltac:(lia) wg tx ty nb ny) as eta.
    destruct ny; exact eta.
  - destruct nx; apply settles_false; intro eq;
      destruct (inspected_sort wg eq l) as [? [bad _]]; discriminate.
  - destruct nx; apply settles_false; intro eq;
      destruct (inspected_pi wg eq l) as [? [? bad]]; discriminate.
  - pose proof (settle_eta_r (i:=i) (j:=j) ih ltac:(lia) wg tx ty nx nd) as eta.
    destruct nx; exact eta.
  - assert (limit : (exists a, x = VBVar a) \/ 2*i + 2*j < k)
      by (destruct vi; [now left|right;lia]).
    pose proof (settle_neutral ih wg tx ty ht pos nx ny limit) as sp.
    destruct nx, ny; exact sp.
Qed.

Print Assumptions settle_heads.
