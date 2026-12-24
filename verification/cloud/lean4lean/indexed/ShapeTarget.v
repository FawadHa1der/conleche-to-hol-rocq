(** The target is an application of the type family. Before reaching
    the product comparison the checker inspects the successor sort. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase ArrowReader DecisionCost.
From Joint Require Import SyncFilter SyncDetect ShapeBase.

From Joint Require ShapeSub ShapeLevel ShapeCompare ShapeFrontSort ShapeFrontExpect ShapeDecl.

Definition cost t k c d := Nat.max (cmp_cost t k c d) (3+right_depth t).

From Joint Require ShapePre.

Lemma bound t k c d : 9 <= cost t k c d.
Proof. unfold cost,cmp_cost. lia. Qed.

Lemma small_tree t p g :
  infer_step (checker 0 ds []) 0 ds [] false g
    (ty t (fun p => fibre (EBVar p)) p) = Decline OutOfFuel.
Proof.
  induction t as [|l ih r _];[reflexivity|]. cbn [ty infer_step]. now rewrite ih.
Qed.

Lemma small_call t x y :
  infer_type_method (checker 1 ds []) empty_context (EApp (EApp (family t) x) y) =
    Decline OutOfFuel.
Proof.
  change (infer_step (checker 0 ds []) 0 ds [] false empty_context
    (EApp (EApp (family t) x) y) = Decline OutOfFuel).
  unfold family,SwitchKey.lam. cbn [infer_step]. now rewrite small_tree.
Qed.

Lemma small_cmp t k c j b d :
  conv 2 (target t k c j b) (statement t d) = Decline OutOfFuel.
Proof.
  unfold conv. change 2 with (S 1). rewrite CrossBase.head_step_eq. unfold defeq_step. cbv zeta.
  set (rec := inference_only _).
  set (x := target _ _ _ _ _). set (y := statement _ _).
  assert (q : core_quick rec 1 empty_context x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec ds empty_context x y = Accept false) by reflexivity.
  assert (i : infer_method rec empty_context x = Decline OutOfFuel) by apply small_call.
  rewrite q,s. unfold core_proof_irrel. now rewrite i.
Qed.

Lemma compare t k c j b d f :
  conv f (target t k c j b) (statement t d) =
  if cost t k c d <=? f then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof.
  assert (low : forall m, m < 9 -> (cost t k c d <=? m) = false) by (intros;apply Nat.leb_gt;pose proof (bound t k c d);lia).
  destruct f as [|[|[|n]]].
  1-3: rewrite low by lia;[reflexivity || apply small_cmp].
  change (S (S (S n))) with (S (2+n)).
  unfold conv. rewrite CrossBase.head_step_eq. unfold defeq_step. cbv zeta.
  set (rec := inference_only _).
  set (x := target _ _ _ _ _). set (y := statement _ _).
  assert (q : core_quick rec (2+n) empty_context x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec ds empty_context x y = Accept false) by reflexivity.
  assert (hx : whnf_core_method rec true empty_context x = Accept (at_index (fork t t) k c)).
  { change (Accept (core_beta (family t) [index k c; major j b]) =
            Accept (at_index (fork t t) k c)).
    now rewrite ShapeSub.beta. }
  assert (hy : whnf_core_method rec true empty_context y = Accept y) by reflexivity.
  rewrite q,s. cbn [Syntax.bind].
  pose proof (ShapePre.preliminary t (index k c) (major j b) d n) as p. fold rec (target t k c j b) x y in p.
  rewrite p. unfold cost.
  destruct (Nat.leb_spec (S (S (right_depth t))) (2+n)) as [ok|small].
  - cbn [Syntax.bind]. rewrite hx,hy. cbn [Syntax.bind core_lazy_delta].
    unfold rec,y. rewrite ShapeCompare.quick.
    destruct (Nat.leb_spec (cmp_cost t k c d) (S (2+n))),
      (Nat.leb_spec (Nat.max (cmp_cost t k c d) (3+right_depth t)) (S (2+n)));try lia;reflexivity.
  - destruct (Nat.leb_spec (Nat.max (cmp_cost t k c d) (3+right_depth t)) (S (2+n)));[lia|reflexivity].
Qed.

Theorem public t k c j b d f :
  defeq f ds [] empty_context (target t k c j b) (statement t d) =
    if cost t k c d <=? f then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|].
  assert (ok : core_supported ds (target t k c j b) = true).
  { unfold target. cbn [core_supported].
    rewrite (ArrowReader.read_supported (ShapeDecl.family_read t) ds),
      (ArrowReader.read_supported (index_read k c) ds),
      (ArrowReader.read_supported (major_read j b) ds). reflexivity. }
  unfold defeq. rewrite ok,(ArrowReader.read_supported (ShapeDecl.header_read t d) ds).
  exact (compare t k c j b d (S f)).
Qed.

Print Assumptions bound.
Print Assumptions small_tree.
Print Assumptions small_call.
Print Assumptions small_cmp.
Print Assumptions compare.
Print Assumptions public.
