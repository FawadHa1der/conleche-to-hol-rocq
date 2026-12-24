(** Account for the right-depth surcharge in the public theorem
    check. Definitions and opaque entries skip that preliminary test. *)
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
From Joint Require Import ShapeBase DLeafBase DExecLevel PrefixMatchRead PrefixMatch PrefixMatchAlias
  DLeafHistory DExecFrontSort.
From Joint Require DLeafDecl GateAdmit DExecLevel.

Definition input s t k c j b d :=
  submit s BodyChecks.fresh [] (statement t d) (gate t k c j b).

Lemma one_fuel t d g p :
  infer 1 ds [] g (ty t (fun _ => closed (tag_type d)) p) = Decline OutOfFuel.
Proof.
  revert p. induction t as [|l ih r _];intro p.
  - destruct d;reflexivity.
  - change (infer_step (checker 0 ds []) 0 ds [] true g
      (ty (fork l r) (fun _ => closed (tag_type d)) p) = Decline OutOfFuel).
    specialize (ih p). change (infer_step (checker 0 ds []) 0 ds [] true g
      (ty l (fun _ => closed (tag_type d)) p) = Decline OutOfFuel) in ih.
    cbn [ty infer_step]. now rewrite ih.
Qed.

Lemma infer_header t d f :
  infer f ds [] empty_context (statement t d) =
  if 2 <=? f then Accept (ESort (kind t)) else Decline OutOfFuel.
Proof.
  destruct f as [|[|n]];[reflexivity|apply one_fuel|].
  exact (constant_sort n true (fork t t) empty_context d 0).
Qed.

Lemma sort_whnf t n :
  whnf (S n) ds [] empty_context (ESort (kind t)) = Accept (ESort (kind t)).
Proof. apply CrossBase.whnf_sort. apply checked. Qed.

Lemma header_check t d f :
  check_header f ds BodyChecks.fresh [] (statement t d) =
  if 2 <=? f then Accept tt else Decline OutOfFuel.
Proof.
  unfold check_header. rewrite (GateAdmit.scope_of_read (DLeafDecl.header_read t d)).
  rewrite infer_header. destruct f as [|[|n]];[reflexivity|reflexivity|].
  cbn [Nat.leb Syntax.bind]. rewrite sort_whnf. reflexivity.
Qed.

Lemma proposition_check t d f :
  check_proposition f ds [] (statement t d) =
  if Nat.max 2 (S (spine t)) <=? f then Accept tt else Decline OutOfFuel.
Proof.
  unfold check_proposition. rewrite infer_header.
  destruct f as [|[|n]].
  - destruct (Nat.leb_spec (Nat.max 2 (S (spine t))) 0);[lia|reflexivity].
  - destruct (Nat.leb_spec (Nat.max 2 (S (spine t))) 1);[lia|reflexivity].
  - cbn [Nat.leb Syntax.bind]. rewrite sort_whnf. cbn [Syntax.bind]. rewrite DExecLevel.zero.
    destruct (Nat.leb_spec (S (spine t)) (S (S n))),
      (Nat.leb_spec (Nat.max 2 (S (spine t))) (S (S n)));try lia;reflexivity.
Qed.

Definition barrier s t :=
  match s with theorem => Nat.max 2 (S (spine t)) | _ => 2 end.

Theorem submit_value s t k c j b d f : s <> assumption ->
  admit f ds (input s t k c j b d) =
  if barrier s t <=? f then
    (_ <- check f ds [] empty_context (gate t k c j b) (statement t d) ;;
      Accept (candidate s t k c j b d))
  else Decline OutOfFuel.
Proof.
  intro has. pose proof (GateAdmit.scope_of_read (DLeafDecl.term_read t k c j b)) as ok.
  destruct s;[contradiction| | | ]; unfold input,submit,admit,checked_constant,barrier;
    rewrite !header_check,ok.
  all: try rewrite proposition_check.
  all: destruct (Nat.leb_spec 2 f);
    try destruct (Nat.leb_spec (Nat.max 2 (S (spine t))) f);try lia;reflexivity.
Qed.

Print Assumptions one_fuel.
Print Assumptions infer_header.
Print Assumptions sort_whnf.
Print Assumptions header_check.
Print Assumptions proposition_check.
Print Assumptions submit_value.
