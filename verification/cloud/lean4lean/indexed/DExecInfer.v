(** Exact inference of the complete application, including the cost
    of the bounded comparison on the two closed minor headers. *)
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
From Joint Require Import SyncFilter SyncDetect ShapeBase DLeafBase DExecLevel.

From Joint Require Import DExecAlphaBase DExecFrontStart.
From Joint Require DExecFront DLeafSub.

Definition infer_cost t k := Nat.max (Nat.max 9 (5+k)) (5+spine t).
Definition price t k := Nat.max (infer_cost t k) (2+extra (fork t t)).

Lemma partial t k c f : synth f (EApp (front t) (index k c)) =
  timed (front_cost t) f (post t (index k c)).
Proof.
  destruct f as [|f];[reflexivity|].
  rewrite GateMinors.application, DExecFront.minors. unfold timed.
  destruct (Nat.leb_spec (front_cost t) (S f)) as [hi|lo];[|reflexivity].
  destruct f as [|f];[unfold front_cost in hi;lia|].
  unfold front_type. cbn [Syntax.bind]. rewrite CrossBase.whnf_pi.
  pose proof (pad_index k c f) as i. change (2+f) with (S (S f)) in i. rewrite i.
  assert (h : instantiate (post t (EBVar 0)) (index k c) = post t (index k c)).
  { unfold instantiate,post. cbn [subst]. rewrite DLeafSub.subst_family. reflexivity. }
  cbn [Syntax.bind]. rewrite h. destruct k;reflexivity.
Qed.

Theorem infer_call t k c j b f : synth f (gate t k c j b) =
  if price t k <=? f then
    if Bool.eqb c b then Accept (target t k c j b) else Reject TypeMismatch
  else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|].
  change (gate t k c j b) with (EApp (EApp (front t) (index k c)) (major j b)).
  rewrite GateMinors.application,partial.
  unfold timed,price,infer_cost,front_cost.
  destruct (Nat.leb_spec (Nat.max (5+spine t) (2+extra (fork t t))) (S f)) as [hi|lo].
  - destruct f as [|f];[lia|]. unfold post. cbn [Syntax.bind].
    rewrite CrossBase.whnf_pi. cbn [Syntax.bind].
    pose proof (pad_major j b f) as h. change (2+f) with (S (S f)) in h. rewrite h.
    cbn [Syntax.bind]. unfold application_type_defeq.
    assert (e : EagerPolicy.is_eager_reduce_argument (major j b) = false)
      by (destruct j,b;reflexivity).
    rewrite e.
    change (defeq_method (checker (S f) ds []) empty_context
      (fibre (index k c)) (tag_type b)) with (conv (S f) (carrier (index k c)) (tag_type b)).
    rewrite SyncFilter.family.
    destruct (Nat.leb_spec (Nat.max 8 (4+k)) (S f)),
      (Nat.leb_spec (Nat.max (Nat.max (Nat.max 9 (5+k)) (5+spine t)) (2+extra (fork t t))) (S (S f)));
      try lia;try reflexivity.
    destruct (Bool.eqb c b);[|reflexivity].
    cbn [require Syntax.bind]. unfold instantiate. cbn [subst].
    rewrite DLeafSub.subst_family,plug_index. reflexivity.
  - destruct (Nat.leb_spec (Nat.max (Nat.max (Nat.max 9 (5+k)) (5+spine t)) (2+extra (fork t t))) (S f));[lia|reflexivity].
Qed.

Print Assumptions partial.
Print Assumptions infer_call.
