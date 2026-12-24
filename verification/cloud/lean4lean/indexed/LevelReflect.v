(** Transfer the executable comparator on named levels to evaluation
    plans over positional levels. Even repeated names may be read. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes UniverseSoundness SemanticModel.
From Joint Require Import UniverseCompleteness HiddenModel.
From Joint Require SupportJoint SupportSurvey.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma recover ps rho n i : index_of_name ps n = Some i ->
  nth i (map rho ps) 0 = rho n.
Proof.
  revert i. induction ps as [|p ps ih];intros i h;cbn in h;[discriminate|].
  destruct (name_eqb n p) eqn:e.
  - apply name_eqb_eq in e. injection h as <-. now subst.
  - destruct (index_of_name ps n) as [j|];[|discriminate].
    injection h as <-. apply ih. reflexivity.
Qed.

Lemma named ps a A : vlevel_of_level ps a = Some A -> forall rho,
  vlevel_eval (map rho ps) A = level_eval rho a.
Proof.
  revert A. induction a;intros A r rho;cbn in r;try discriminate.
  - injection r as <-. reflexivity.
  - destruct (vlevel_of_level ps a) as [x|];[|discriminate].
    injection r as <-. cbn. now rewrite (IHa x eq_refl rho).
  - destruct (vlevel_of_level ps a1) as [x|], (vlevel_of_level ps a2) as [y|];
      try discriminate. injection r as <-. cbn.
    now rewrite (IHa1 x eq_refl rho),(IHa2 y eq_refl rho).
  - destruct (vlevel_of_level ps a1) as [x|], (vlevel_of_level ps a2) as [y|];
      try discriminate. injection r as <-. cbn.
    now rewrite (IHa1 x eq_refl rho),(IHa2 y eq_refl rho).
  - destruct (index_of_name ps n) as [i|] eqn:hit;[|discriminate].
    injection r as <-. exact (@recover ps rho n i hit).
Qed.

Section Pair.
Context {ps:list name} {u v:level} {a b:VLevel}
  (ru:vlevel_of_level ps u = Some a) (rv:vlevel_of_level ps v = Some b).
Let wa := @vlevel_of_level_wf _ _ _ ru.
Let wb := @vlevel_of_level_wf _ _ _ rv.

Theorem equal :
  run (SupportJoint.compare (length ps) a) b = true <->
  forall rho, level_eval rho u = level_eval rho v.
Proof.
  rewrite (SupportJoint.decision wa wb). split.
  - intros all rho. now rewrite <- (@named ps u a ru rho),<- (@named ps v b rv rho).
  - intros all xs. rewrite (@vlevel_of_level_eval ps xs _ _ ru),
      (@vlevel_of_level_eval ps xs _ _ rv). apply all.
Qed.

Theorem ordered :
  run (SupportJoint.compare (length ps) (VLMax a b)) b = true <->
  forall rho, level_eval rho u <= level_eval rho v.
Proof.
  assert (r : vlevel_wf (length ps) (VLMax a b)) by exact (conj wa wb).
  rewrite (SupportJoint.decision r wb). cbn [vlevel_eval]. split.
  - intros all rho. specialize (all (map rho ps)).
    rewrite (@named ps u a ru rho),(@named ps v b rv rho) in all. lia.
  - intros all xs. rewrite (@vlevel_of_level_eval ps xs _ _ ru),
      (@vlevel_of_level_eval ps xs _ _ rv). apply Nat.max_r,all.
Qed.

Theorem equivalence fuel bit : level_equiv fuel u v = Accept bit ->
  bit = run (SupportJoint.compare (length ps) a) b.
Proof.
  intro h. pose proof (@level_equiv_decision_complete _ _ _ _ h) as test.
  rewrite <-equal in test. destruct bit, (run _ _);intuition discriminate.
Qed.

Theorem dominance fuel bit : level_le fuel u v = Accept bit ->
  bit = run (SupportJoint.compare (length ps) (VLMax a b)) b.
Proof.
  intro h. pose proof (@level_le_decision_complete _ _ _ _ h) as test.
  rewrite <-ordered in test. destruct bit, (run _ _);intuition discriminate.
Qed.

End Pair.

Print Assumptions recover.
Print Assumptions named.
Print Assumptions equal.
Print Assumptions ordered.
Print Assumptions equivalence.
Print Assumptions dominance.
