(** Exact cost of raw conversion at a shared source type with the
    original bottom interpretation. The extra right-spine unit
    accounts for the final imax 1 0 in every type. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require DLeafDecide CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require BottomRawInfer BottomCompare.

Definition fallback a :=
  Nat.max 2 (Nat.max (S (ShapeBase.right_depth (AtomView.shape a))) (BottomCompare.bill a a)).

Fixpoint price (t u:tm Arrows.tree) (a:Arrows.tree) {struct t} : nat :=
  if core_alpha_eq (body t) (body u) then 1 else
  match t,u,a with
  | Arrows.lam _ v,Arrows.lam _ w,arr x y =>
      S (Nat.max (BottomCompare.bill x x) (price v w y))
  | _,_,_ => S (fallback a)
  end.

Lemma positive t u a : 0<price t u a.
Proof. destruct t,u,a;cbn [price];destruct (core_alpha_eq _ _);lia. Qed.

Lemma budget m n f :
  (Nat.max m n <=? f)=((m <=? f) && (n <=? f)).
Proof.
  destruct (Nat.leb_spec (Nat.max m n) f),(Nat.leb_spec m f),(Nat.leb_spec n f);try lia;reflexivity.
Qed.

Section Environment.
Variable env : environment.

Lemma conversion a b n g :
  defeq_method (checker n env []) g (paint a) (paint b) =
  if BottomCompare.bill a b <=? n then Accept (BottomCompare.same a b) else Decline OutOfFuel.
Proof. exact (@BottomCompare.compare env a b n g). Qed.

Lemma cost n G H t u a :
  typed (compatible bit) G t a -> typed (compatible bit) H u a ->
  ctx G=ctx H ->
  core_proof_irrel (inference_only (checker n env [])) n (ctx G) (body t) (body u) =
  if fallback a <=? n then Accept (Some true) else Decline OutOfFuel.
Proof.
  intros left right context_eq. unfold fallback. rewrite !budget.
  destruct n as [|[|n]];[reflexivity|apply (@BottomRawInfer.low env G t u a left)|].
  unfold core_proof_irrel. rewrite (@BottomRawInfer.unchecked env n G t a left).
  cbn [Syntax.bind]. rewrite BottomRawInfer.universe. cbn [Syntax.bind]. rewrite BottomLevel.zero.
  destruct (S (ShapeBase.right_depth (AtomView.shape a)) <=? S (S n));[|reflexivity].
  cbn [Syntax.bind]. rewrite context_eq,(@BottomRawInfer.unchecked env n H u a right).
  cbn [Syntax.bind].
  change (defeq_method (inference_only ?k)) with (defeq_method k).
  rewrite conversion,(proj2 (BottomCompare.agrees a a) eq_refl).
  destruct (BottomCompare.bill a a <=? S (S n));reflexivity.
Qed.

Definition ordinary_case n G t u :=
  let rec:=inference_only (checker n env []) in
  core_quick rec n (ctx G) (body t) (body u)=
    (if core_alpha_eq (body t) (body u) then Accept (Some true) else Accept None) /\
  core_true_shortcut rec env (ctx G) (body t) (body u)=Accept false.

Lemma ordinary n G H t u a :
  typed (compatible bit) G t a -> typed (compatible bit) H u a ->
  ctx G=ctx H -> ordinary_case n G t u ->
  price t u a = (if core_alpha_eq (body t) (body u) then 1 else S (fallback a)) ->
  defeq_method (checker (S n) env []) (ctx G) (body t) (body u) =
    if price t u a <=? S n then Accept true else Decline OutOfFuel.
Proof.
  intros left right context_eq [quick sh] bill. rewrite bill.
  rewrite CrossBase.head_step_eq. unfold defeq_step. cbv zeta.
  rewrite quick. destruct (core_alpha_eq _ _);[reflexivity|]. cbn [Syntax.bind].
  rewrite sh. cbn [Syntax.bind]. rewrite (@cost n G H t u a left right context_eq).
  change (S ?k <=? S n) with (k <=? n).
  destruct (fallback a <=? n);reflexivity.
Qed.

Theorem exact_cost G H t u a f :
  typed (compatible bit) G t a -> typed (compatible bit) H u a ->
  ctx G=ctx H ->
  defeq_method (checker f env []) (ctx G) (body t) (body u) =
    if price t u a <=? f then Accept true else Decline OutOfFuel.
Proof.
  revert G H u a f. induction t as [i|x t ih|fn ih y jh];intros G H u a f left right context_eq;
    destruct f as [|n];try (rewrite (proj2 (Nat.leb_gt _ _) (positive _ _ _));reflexivity).
  - apply (@ordinary n G H _ _ a left right context_eq);[destruct u;split;reflexivity|reflexivity].
  - destruct u as [i|z u|fn v].
    + apply (@ordinary n G H _ _ a left right context_eq);[split;reflexivity|reflexivity].
    + destruct a as [i|a b].
      * pose proof (DLeafDecide.computes left) as bad. cbn [DLeafDecide.synth classify] in bad.
        destruct (DLeafDecide.synth _ _ _);discriminate.
      * destruct (@BottomRawInfer.unpack G x t a b left) as [dx bt].
        destruct (@BottomRawInfer.unpack H z u a b right) as [dz bu].
        assert (same : ctx (x::G)=ctx (z::H)).
        { cbn [ctx]. now rewrite dx,dz,context_eq. }
        pose proof (ih _ _ _ _ n bt bu same) as rest.
        cbn [ctx] in rest. rewrite dx in rest.
        cbn [price]. rewrite !BottomView.lambda,dx,dz.
        rewrite CrossBase.head_step_eq. unfold defeq_step,core_quick. cbv zeta.
        destruct (core_alpha_eq _ _);[reflexivity|].
        change (defeq_method (inference_only ?k)) with (defeq_method k).
        rewrite conversion,rest,(proj2 (BottomCompare.agrees a a) eq_refl).
        change (S ?k <=? S n) with (k <=? n). rewrite budget.
        destruct (BottomCompare.bill a a <=? n),(price t u b <=? n);reflexivity.
    + apply (@ordinary n G H _ _ a left right context_eq);[split;reflexivity|reflexivity].
  - apply (@ordinary n G H _ _ a left right context_eq);[destruct u;split;reflexivity|reflexivity].
Qed.

Theorem public G t u a f :
  typed (compatible bit) G t a -> typed (compatible bit) G u a ->
  defeq f env [] (ctx G) (body t) (body u) =
    if price t u a <=? f then Accept true else Decline OutOfFuel.
Proof.
  intros lt rt. rewrite <-(@exact_cost G G t u a f lt rt eq_refl).
  destruct f;[reflexivity|]. unfold defeq. now rewrite !BottomRawInfer.support.
Qed.

End Environment.

Print Assumptions positive.
Print Assumptions cost.
Print Assumptions ordinary.
Print Assumptions exact_cost.
Print Assumptions public.
