(** Exact cost of checking both identity minors. A successful
    motive check already covers their sort costs. A large closed
    header can still exhaust the alpha budget on a long left path. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase GateMinors.
From Joint Require Import SyncFilter SyncDetect ShapeBase.

From Joint Require Import ShapeAlphaBase ShapeFrontStart.
From Joint Require ShapeSub ShapeFrontExpect ShapeFrontMinor.

Lemma minor t d n : right_depth t <= n ->
  application_type_defeq (checker (3+n) ds []) empty_context (arm t d)
    (expected t d) (statement t d) =
  if extra (fork t t) <=? 2+n then Accept true else Decline OutOfFuel.
Proof. intro le. exact (@ShapeFrontMinor.compare t d n le). Qed.

Lemma substitute_front t p x : subst p x (front_type t) = front_type t.
Proof.
  unfold front_type,post. cbn [subst]. now rewrite ShapeSub.subst_family.
Qed.

Lemma substitute_minor t x :
  instantiate (EPi nameR BDefault (expected t false) (front_type t)) x =
    EPi nameR BDefault (expected t false) (front_type t).
Proof.
  unfold instantiate,expected. cbn [subst].
  rewrite substitute_front, ShapeSub.subst_family. reflexivity.
Qed.

Lemma minors t f : synth f (front t) = timed (front_cost t) f (front_type t).
Proof.
  destruct f as [|f];[reflexivity|].
  change (front t) with (EApp (EApp (start t) (arm t true)) (arm t false)).
  rewrite GateMinors.application,(GateMinors.application _ _ (arm t true)),base.
  unfold timed,front_cost. destruct (Nat.leb_spec (5+right_depth t) (S f)) as [hi|lo].
  - destruct f as [|[|[|n]]];try lia.
    assert (le : right_depth t <= n) by lia.
    unfold both. cbn [Syntax.bind]. rewrite CrossBase.whnf_pi. cbn [Syntax.bind].
    change (S (S (S n))) with (3+n).
    pose proof (ShapeFrontExpect.arm_infer t true (2+n)) as left.
    pose proof (ShapeFrontExpect.arm_infer t false (2+n)) as right.
    change (2+(2+n)) with (S (3+n)) in left,right.
    rewrite left,right. cbn [Syntax.bind]. rewrite minor by exact le.
    destruct (Nat.leb_spec (extra (fork t t)) (2+n)) as [under|over].
    + cbn [require Syntax.bind]. rewrite substitute_minor.
      change (3+n) with (S (2+n)). rewrite CrossBase.whnf_pi. cbn [Syntax.bind].
      change (S (2+n)) with (3+n). rewrite minor by exact le.
      rewrite (proj2 (Nat.leb_le _ _) under). cbn [require Syntax.bind].
      unfold instantiate. rewrite substitute_front. destruct (Nat.leb_spec (Nat.max (5+right_depth t) (2+extra (fork t t))) (S (3+n)));[reflexivity|lia].
    + destruct (Nat.leb_spec (Nat.max (5+right_depth t) (2+extra (fork t t))) (S (3+n)));[lia|reflexivity].
  - destruct (Nat.leb_spec (Nat.max (5+right_depth t) (2+extra (fork t t))) (S f));[lia|reflexivity].
Qed.

Print Assumptions minor.
Print Assumptions substitute_front.
Print Assumptions substitute_minor.
Print Assumptions minors.
