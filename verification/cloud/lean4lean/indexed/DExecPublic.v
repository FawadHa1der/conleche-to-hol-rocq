(** Exact all-fuel outcomes of the checked operations. The first
    failure ends the test even when a later comparison is very deep. *)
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
From Joint Require Import SyncFilter SyncDetect ShapeBase DLeafBase DExecLevel.

From Joint Require DLeafSub DExecLevel ShapeCompare DExecFrontSort DExecFrontExpect DLeafDecl.
From Joint Require DExecTarget DExecPre.
From Joint Require Import DExecAlphaBase DExecInfer.
From Joint Require DExecRaw DExecSubmit.

From Joint Require Import DExecRaw.
Definition matches c b d := Bool.eqb c b && Bool.eqb c d.

Lemma agrees c b d : matches c b d = true <-> c = b /\ c = d.
Proof. unfold matches. rewrite andb_true_iff,!Bool.eqb_true_iff. reflexivity. Qed.

Definition fee t k c b d :=
  if Bool.eqb c b then Nat.max (price t k) (DExecTarget.cost t k c d) else price t k.

Definition checked {A} t k c b d f (x:A) :=
  if fee t k c b d <=? f then if matches c b d then Accept x else Reject TypeMismatch
  else Decline OutOfFuel.

Definition equality t k c b d f :=
  _ <- checked t k c b d f tt ;;
    if raw_cost t k c d <=? f then Accept tt else Decline OutOfFuel.

Lemma lower t k c b d : 9 <= fee t k c b d /\ 5+spine t <= fee t k c b d.
Proof. unfold fee,price,infer_cost. destruct (Bool.eqb c b);lia. Qed.

Lemma header t d f : sort_of (checker f ds []) empty_context (statement t d) =
  if 2 <=? f then Accept (kind t) else Decline OutOfFuel.
Proof.
  destruct f as [|[|n]];[reflexivity| |apply DExecFrontExpect.sorted].
  unfold sort_of.
  change (infer_method (checker 1 ds []) empty_context (statement t d)) with
    (infer 1 ds [] empty_context (statement t d)).
  rewrite DExecSubmit.infer_header. reflexivity.
Qed.

Theorem type_check t k c j b d f :
  check f ds [] empty_context (gate t k c j b) (statement t d) = checked t k c b d f tt.
Proof.
  unfold check. rewrite header.
  destruct (Nat.leb_spec 2 f) as [hi|lo].
  - cbn [Syntax.bind]. pose proof (infer_call t k c j b f) as h. unfold synth in h. rewrite h.
    unfold checked,fee,matches.
    destruct (Bool.eqb c b);cbn [andb];destruct (Nat.leb_spec (price t k) f);try reflexivity.
    + cbn [Syntax.bind]. rewrite DExecTarget.public.
      destruct (Nat.leb_spec (DExecTarget.cost t k c d) f),
        (Nat.leb_spec (Nat.max (price t k) (DExecTarget.cost t k c d)) f);try lia;
        destruct (Bool.eqb c d);reflexivity.
    + destruct (Nat.leb_spec (Nat.max (price t k) (DExecTarget.cost t k c d)) f);[lia|reflexivity].
  - unfold checked. pose proof (lower t k c b d).
    destruct (Nat.leb_spec (fee t k c b d) f);[lia|reflexivity].
Qed.

Theorem checked_equality t k c j b d f :
  check_defeq f ds [] empty_context (gate t k c j b) (arm t d) = equality t k c b d f.
Proof.
  unfold check_defeq,equality.
  rewrite <- (type_check t k c j b d f). unfold check. rewrite header.
  pose proof (infer_call t k c j b f) as h. unfold synth in h. rewrite h.
  destruct f as [|[|n]];try reflexivity.
  change (S (S n)) with (2+n).
  cbn [Syntax.bind Nat.leb].
  pose proof (DExecFrontExpect.arm_infer t d n) as a. unfold synth in a. rewrite a.
  destruct (price t k <=? 2+n), (Bool.eqb c b);try reflexivity.
  cbn [Syntax.bind]. rewrite DExecTarget.public.
  destruct (DExecTarget.cost t k c d <=? 2+n);[|reflexivity].
  destruct (Bool.eqb c d) eqn:e;[|reflexivity].
  cbn [Syntax.bind require]. rewrite DExecRaw.raw,e.
  destruct (raw_cost t k c d <=? 2+n);reflexivity.
Qed.

Print Assumptions agrees.
Print Assumptions lower.
Print Assumptions header.
Print Assumptions type_check.
Print Assumptions checked_equality.
