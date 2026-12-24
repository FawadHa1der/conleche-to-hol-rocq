(** Comparing the instantiated family with an identity type forces
    the index, twice on success. Both recursive calls get the same fuel. *)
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
From Joint Require Import SyncFilter SyncDetect Motive.
From Joint Require Import MotiveInfer.
From Joint Require MotiveUnder.

Definition reduced k c :=
  EPi NameAnon BDefault (carrier (index k c)) (carrier (index k c)).

Lemma lift_index k c : lift 1 0 (index k c) = index k c.
Proof.
  induction k as [|k ih];[destruct c;reflexivity|].
  change (EApp (SwitchKey.lam (eT one) (EBVar 0)) (lift 1 0 (index k c)) =
    EApp (SwitchKey.lam (eT one) (EBVar 0)) (index k c)).
  now rewrite ih.
Qed.

Lemma beta k c j b :
  core_beta Motive.family [index k c; major j b] = reduced k c.
Proof.
  change (EPi NameAnon BDefault (carrier (index k c))
    (carrier (lift 1 0 (index k c))) = reduced k c).
  now rewrite lift_index.
Qed.

Lemma cmp k c j b d n :
  conv (3+n) (target k c j b) (statement d) =
    (ok <- conv (2+n) (carrier (index k c)) (tag_type d) ;;
     if ok then MotiveUnder.conv
       (push_binding empty_context (carrier (index k c)) None)
       (2+n) (carrier (index k c)) (tag_type d)
     else Accept false).
Proof.
  unfold conv at 1. change (3+n) with (S (2+n)). rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  set (x := target _ _ _ _). set (y := statement d).
  assert (q : core_quick rec (2+n) empty_context x y = Accept None) by reflexivity.
  assert (s : core_true_shortcut rec ds empty_context x y = Accept false) by reflexivity.
  assert (p : core_proof_irrel rec (2+n) empty_context x y = Accept None) by reflexivity.
  assert (hx : whnf_core_method rec true empty_context x = Accept (reduced k c)).
  { change (Accept (core_beta Motive.family [index k c; major j b]) = Accept (reduced k c)).
    now rewrite beta. }
  assert (hy : whnf_core_method rec true empty_context y = Accept y) by reflexivity.
  rewrite q,s,p,hx,hy. cbn [Syntax.bind].
  cbn [core_lazy_delta].
  set (g := push_binding empty_context (carrier (index k c)) None).
  assert (after : core_quick rec (2+n) empty_context (reduced k c) y =
    (ok <- conv (2+n) (carrier (index k c)) (tag_type d) ;;
     if ok then ok' <- MotiveUnder.conv g (2+n) (carrier (index k c)) (tag_type d) ;;
        Accept (Some ok') else Accept (Some false))) by (destruct k;reflexivity).
  rewrite after.
  destruct (conv (2+n) (carrier (index k c)) (tag_type d)) as [[|]| |];try reflexivity.
  destruct (MotiveUnder.conv g (2+n) (carrier (index k c)) (tag_type d));reflexivity.
Qed.

Lemma compare k c j b d f :
  conv f (target k c j b) (statement d) =
    if cost k <=? f then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof.
  destruct f as [|[|[|n]]];try reflexivity.
  change (S (S (S n))) with (3+n). rewrite cmp.
  rewrite SyncFilter.family, MotiveUnder.family. unfold cost.
  destruct (Nat.leb_spec (Nat.max 8 (4+k)) (2+n)),
    (Nat.leb_spec (Nat.max 9 (5+k)) (3+n));try lia;destruct c,d;reflexivity.
Qed.

Theorem public k c j b d f :
  defeq f ds [] empty_context (target k c j b) (statement d) =
    if cost k <=? f then Accept (Bool.eqb c d) else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|].
  assert (ok : core_supported ds (target k c j b) = true).
  { unfold target. cbn [core_supported].
    rewrite (ArrowReader.read_supported (index_read k c) ds),
      (ArrowReader.read_supported (major_read j b) ds). reflexivity. }
  unfold defeq. rewrite ok.
  assert (good : core_supported ds (statement d) = true) by (destruct d;reflexivity).
  rewrite good. exact (compare k c j b d (S f)).
Qed.

Print Assumptions lift_index.
Print Assumptions beta.
Print Assumptions cmp.
Print Assumptions compare.
Print Assumptions public.
