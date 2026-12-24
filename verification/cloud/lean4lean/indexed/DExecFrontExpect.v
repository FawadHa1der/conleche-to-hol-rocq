(** Sorts used in the proof shortcut and in the public check. *)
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

From Joint Require Import DExecFrontSort.
From Joint Require DLeafSub ShapeCompare.

Lemma unchecked t n g x y :
  infer_type_method (checker (2+n) ds []) g (EApp (EApp (family t) x) y)
    = Accept (ESort (kind t)).
Proof.
  pose proof (family_sort t n false g) as h.
  change (step n false g (EApp (EApp (family t) x) y) = Accept (ESort (kind t))).
  unfold step in *. cbn [infer_step]. rewrite h. reflexivity.
Qed.

Lemma arm_type t b n g mode :
  step n mode g (arm t b) = Accept (statement t b).
Proof.
  assert (h := constant_sort n true t g b 0).
  change (step n mode g (ELam NameAnon BDefault (at_tag t b) (EBVar 0))
     = Accept (fixed (fork t t) (closed (tag_type b)))).
  rewrite ShapeCompare.fixed_pair. fold (at_tag t b).
  change (step n true g (at_tag t b) = Accept (ESort (univ t))) in h.
  unfold step in *. cbn [infer_step]. rewrite h. cbn [Syntax.bind]. rewrite CrossBase.whnf_sort by apply checked.
  destruct mode;change (Accept (EPi NameAnon BDefault (at_tag t b) (lift 1 0 (at_tag t b))) = Accept (EPi NameAnon BDefault (at_tag t b) (at_tag t b)));
    now rewrite DLeafSub.lift_tag.
Qed.

Lemma arm_infer t b n : synth (2+n) (arm t b) = Accept (statement t b).
Proof. exact (arm_type t b n empty_context true). Qed.

Lemma arm_unchecked t b n g :
  infer_type_method (checker (2+n) ds []) g (arm t b) = Accept (statement t b).
Proof. exact (arm_type t b n g false). Qed.

Lemma sorted t b n g :
  sort_of (checker (2+n) ds []) g (statement t b) = Accept (kind t).
Proof.
  assert (h : infer_method (checker (2+n) ds []) g (statement t b) = Accept (ESort (kind t)))
    by exact (constant_sort n true (fork t t) g b 0).
  unfold sort_of. rewrite h. cbn [Syntax.bind]. change (2+n) with (S (1+n)).
  rewrite CrossBase.whnf_sort by apply checked. reflexivity.
Qed.

Print Assumptions unchecked.
Print Assumptions arm_type.
Print Assumptions arm_infer.
Print Assumptions arm_unchecked.
Print Assumptions sorted.
