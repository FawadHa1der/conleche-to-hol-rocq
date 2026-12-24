(** At a constant motive, raw conversion takes a proof shortcut.
    The public checked API first verifies the entire tree. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase.
From Joint Require Import SyncFilter SyncDetect.
From Joint Require GatesMask GatesMaskTyping GatesCount ArrowReader.
From Joint Require Import GateMinors.
Import GatesMask GatesMaskTyping.
From Joint Require Import GateBill.

Lemma raw_gate i t l r d f :
  conv f (gate i t l r) (output d) =
    if 5 <=? f then Accept true else Decline OutOfFuel.
Proof. destruct f as [|[|[|[|[|f]]]]];destruct d;reflexivity. Qed.

Theorem raw m s k j b l r d f :
  defeq f ds [] empty_context (program m s (fork k j b l r)) (output d) =
    if 5 <=? f then Accept true else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|].
  destruct (GatesMask.reading m s (fork k j b l r)) as [x rx].
  unfold defeq. rewrite (ArrowReader.read_supported rx ds),
    (ArrowReader.read_supported (read_output d) ds),render.
  exact (raw_gate _ _ _ _ d (S f)).
Qed.

Lemma output_type d n : synth (2+n) (output d) = Accept truth.
Proof. destruct d;reflexivity. Qed.

Lemma target_compare k c j b f :
  defeq f ds [] empty_context (target k c j b) truth =
    if 4 <=? f then Accept true else Decline OutOfFuel.
Proof.
  destruct f as [|f];[reflexivity|].
  assert (ok : core_supported ds (target k c j b) = true).
  { unfold target. cbn [core_supported].
    rewrite (ArrowReader.read_supported (index_read k c) ds),
      (ArrowReader.read_supported (major_read j b) ds). reflexivity. }
  unfold defeq. rewrite ok. destruct f as [|[|[|f]]];reflexivity.
Qed.

Theorem checked m s k j b l r d f :
  let a := fork k j b l r in
  check_defeq f ds [] empty_context (program m s a) (output d) =
    pay f (visit m s a) tt.
Proof.
  intro a. unfold check_defeq. pose proof (inference m s k j b l r f) as h.
  change (infer f ds [] empty_context (program m s a) =
    pay f (visit m s a) (ty m s a)) in h. rewrite h.
  unfold pay. destruct (Nat.leb_spec (fuel (visit m s a)) f) as [hi|lo];[|reflexivity].
  destruct (pass (visit m s a));[|reflexivity].
  assert (enough : 9 <= f) by (eapply Nat.le_trans;[exact (minimum m s k j b l r)|exact hi]).
  assert (out : infer f ds [] empty_context (output d) = Accept truth).
  { replace f with (2+(f-2)) by lia. exact (output_type d (f-2)). }
  rewrite out. unfold a. cbn [Syntax.bind ty]. rewrite raw,target_compare.
  rewrite (proj2 (Nat.leb_le _ _) (ltac:(lia) : 5 <= f)),
          (proj2 (Nat.leb_le _ _) (ltac:(lia) : 4 <= f)). reflexivity.
Qed.

Theorem type_check m s k j b l r f :
  let a := fork k j b l r in
  check f ds [] empty_context (program m s a) truth =
    pay f (visit m s a) tt.
Proof.
  intros a. unfold a. pose proof (minimum m s k j b l r).
  destruct f as [|[|f]].
  - unfold pay. destruct (Nat.leb_spec (fuel (visit m s (fork k j b l r))) 0);[lia|reflexivity].
  - unfold pay. destruct (Nat.leb_spec (fuel (visit m s (fork k j b l r))) 1);[lia|reflexivity].
  - unfold check. rewrite (inference m s k j b l r (S (S f))).
    assert (h : exists u, sort_of (checker (S (S f)) ds []) empty_context truth = Accept u)
      by (eexists;reflexivity).
    destruct h as [u ->]. unfold pay.
    destruct (Nat.leb_spec (fuel (visit m s (fork k j b l r))) (S (S f)));[|reflexivity].
    destruct (pass (visit m s (fork k j b l r)));[|reflexivity].
    cbn [Syntax.bind ty]. rewrite target_compare.
    rewrite (proj2 (Nat.leb_le _ _) (ltac:(lia) : 4 <= S (S f))). reflexivity.
Qed.

Print Assumptions raw_gate.
Print Assumptions raw.
Print Assumptions output_type.
Print Assumptions target_compare.
Print Assumptions checked.
Print Assumptions type_check.
