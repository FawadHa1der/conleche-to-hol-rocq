(** Public inference synthesizes the family applied to the written
    index and the computed major. Checking the minors costs five. *)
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

Definition front :=
  EApp (EApp (EApp (EConst nameF [one]) Motive.family) (arm true)) (arm false).
Definition post i := EPi LimitGate.major BDefault (carrier i)
  (EApp (EApp Motive.family (lift 1 0 i)) (EBVar 0)).
Definition front_type := EPi ix BDefault (eT one) (post (EBVar 0)).
Definition target k c j b := EApp (EApp Motive.family (index k c)) (major j b).

Lemma minors f : synth f front = timed 5 f front_type.
Proof. destruct f as [|[|[|[|[|f]]]]];reflexivity. Qed.

Lemma partial k c f : synth f (EApp front (index k c)) =
   timed 5 f (post (index k c)).
Proof.
  destruct f as [|f];[reflexivity|].
  pose proof (minors (S f)) as h.
  unfold synth in *. rewrite CrossBase.infer_step_eq in *.
  cbn [infer_step]. rewrite h.
  destruct f as [|[|[|[|f]]]];try reflexivity.
  pose proof (pad_index k c (3+f)) as i.
  change (synth (S (4+f)) (index k c) = Accept (eT one)) in i.
  unfold synth in i. rewrite CrossBase.infer_step_eq in i.
  change (4+f) with (S (S (S (S f)))) in i. rewrite i. destruct k;reflexivity.
Qed.

Theorem infer_call k c j b f : synth f (gate k c j b) =
  verdict f k c b (target k c j b).
Proof.
  destruct f as [|f];[reflexivity|]. pose proof (partial k c (S f)) as h.
  change (synth (S f) (EApp (EApp front (index k c)) (major j b)) = verdict (S f) k c b (target k c j b)).
  unfold synth in *. rewrite CrossBase.infer_step_eq in *.
  cbn [infer_step] in h |- *. rewrite h.
  destruct f as [|[|[|[|f]]]];try reflexivity.
  pose proof (pad_major j b (3+f)) as i.
  change (synth (S (4+f)) (major j b) = Accept (tag_type b)) in i.
  unfold synth in i. rewrite CrossBase.infer_step_eq in i.
  change (4+f) with (S (S (S (S f)))) in i. rewrite i.
  cbn [timed Nat.leb Syntax.bind]. unfold post. rewrite CrossBase.whnf_pi. cbn [Syntax.bind]. unfold application_type_defeq.
  assert (e : EagerPolicy.is_eager_reduce_argument (major j b) = false)
    by (destruct j,b;reflexivity).
  rewrite e. pose proof (SyncFilter.family k c b (4+f)) as fam. unfold conv in fam.
  change (4+f) with (S (S (S (S f)))) in fam. rewrite fam.
  unfold verdict,cost.
  destruct (Nat.leb_spec (Nat.max 8 (4+k)) (S (S (S (S f))))),
    (Nat.leb_spec (Nat.max 9 (5+k)) (S (S (S (S (S f))))));try lia;try reflexivity.
  destruct (Bool.eqb c b);[|reflexivity].
  change (Accept (EApp (EApp Motive.family (subst 0 (major j b) (lift 1 0 (index k c)))) (major j b)) =
          Accept (target k c j b)).
  now rewrite plug_index.
Qed.

Print Assumptions minors.
Print Assumptions partial.
Print Assumptions infer_call.
