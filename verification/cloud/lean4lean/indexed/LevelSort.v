(** Public sort comparison prices syntactic equality and type checking
    differently. The numerical answer is shared by the two stages. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes UniverseSoundness SemanticModel.
From Joint Require Import UniverseCompleteness HiddenModel.
From Joint Require SupportJoint SupportSurvey.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require LevelNormalize LevelReflect WinnerExact.
From Joint Require LevelThreshold.

Lemma literal u v : level_eqb u v = true -> u = v.
Proof.
  revert v. induction u;destruct v;cbn;intro h;try discriminate;try reflexivity;
    try (f_equal;apply name_eqb_eq;exact h);try (f_equal;apply IHu;exact h);
    apply andb_true_iff in h as [a b];f_equal;auto.
Qed.

Lemma step env ps g u v n :
  defeq (S n) env ps g (ESort u) (ESort v) =
    if level_eqb u v then Accept true else level_equiv n u v.
Proof.
  change (defeq_step (checker n env ps) n env ps g (ESort u) (ESort v) = if level_eqb u v then Accept true else level_equiv n u v).
  unfold defeq_step,core_quick. cbv zeta.
  change (core_alpha_eq (ESort u) (ESort v)) with (level_eqb u v).
  destruct (level_eqb u v);[reflexivity|]. destruct (level_equiv n u v);reflexivity.
Qed.

Definition raw_fuel u v :=
  if level_eqb u v then 1 else S (LevelThreshold.fuel u v).

Definition checked_fuel u v :=
  if level_eqb u v then 1 else S (S (LevelThreshold.fuel u v)).

Section Read.
Context {ps:list name} {u v:level} {a b:VLevel}
  (ru:vlevel_of_level ps u = Some a) (rv:vlevel_of_level ps v = Some b).
Let answer := run (SupportJoint.compare (length ps) a) b.

Lemma decision : answer = true <-> forall rho, level_eval rho u = level_eval rho v.
Proof. exact (@LevelReflect.equal ps u v a b ru rv). Qed.

Lemma syntactic : level_eqb u v = true -> answer = true.
Proof. intro h. apply decision. now rewrite (literal h). Qed.

Lemma next : run (SupportJoint.compare (length ps) (VLSucc a)) (VLSucc b) = answer.
Proof.
  assert (x : vlevel_of_level ps (LSucc u) = Some (VLSucc a)) by (cbn;now rewrite ru).
  assert (y : vlevel_of_level ps (LSucc v) = Some (VLSucc b)) by (cbn;now rewrite rv).
  assert (eq : run (SupportJoint.compare (length ps) (VLSucc a)) (VLSucc b) = true <-> answer = true).
  { rewrite (@LevelReflect.equal ps _ _ _ _ x y),decision. cbn [level_eval]. split;intros h rho;specialize (h rho);lia. }
  assert (same : forall x y:bool, (x=true <-> y=true) -> x=y)
    by (intros [] []; intuition discriminate). exact (same _ _ eq).
Qed.

Theorem raw env g f : defeq f env ps g (ESort u) (ESort v) =
  if raw_fuel u v <=? f then Accept answer else Decline OutOfFuel.
Proof.
  unfold raw_fuel. destruct f as [|n];[destruct (level_eqb u v);reflexivity|].
  rewrite step. destruct (level_eqb u v) eqn:h.
  - now rewrite (syntactic h).
  - exact (proj1 (@LevelThreshold.exact ps u v a b n ru rv)).
Qed.

Theorem checked env g f : check_level ps u = Accept tt -> check_level ps v = Accept tt ->
  check_defeq f env ps g (ESort u) (ESort v) =
    if checked_fuel u v <=? f then require answer TypeMismatch else Decline OutOfFuel.
Proof.
  intros ok good. unfold checked_fuel. destruct f as [|n];[destruct (level_eqb u v);reflexivity|].
  assert (i : forall x, check_level ps x = Accept tt ->
    infer (S n) env ps g (ESort x) = Accept (ESort (LSucc x))).
  { intros x h. change ((_ <- check_level ps x ;; Accept (ESort (LSucc x))) = Accept (ESort (LSucc x))). now rewrite h. }
  unfold check_defeq. rewrite (i u ok),(i v good). cbn [Syntax.bind].
  rewrite !step. cbn [level_eqb]. destruct (level_eqb u v) eqn:lit.
  - rewrite (syntactic lit). reflexivity.
  - assert (x : vlevel_of_level ps (LSucc u) = Some (VLSucc a)) by (cbn;now rewrite ru).
    assert (y : vlevel_of_level ps (LSucc v) = Some (VLSucc b)) by (cbn;now rewrite rv).
    rewrite (proj1 (@LevelThreshold.exact ps _ _ _ _ n x y)),next,
      (proj1 (@LevelThreshold.exact ps _ _ _ _ n ru rv)).
    unfold LevelThreshold.reply. fold answer.
    change (LevelThreshold.fuel (LSucc u) (LSucc v)) with (S (LevelThreshold.fuel u v)).
    change (S (S (LevelThreshold.fuel u v)) <=? S n) with (S (LevelThreshold.fuel u v) <=? n).
    destruct (Nat.leb_spec (S (LevelThreshold.fuel u v)) n),
      (Nat.leb_spec (LevelThreshold.fuel u v) n);try lia;destruct answer;reflexivity.
Qed.
End Read.

Print Assumptions literal.
Print Assumptions step.
Print Assumptions decision.
Print Assumptions syntactic.
Print Assumptions next.
Print Assumptions raw.
Print Assumptions checked.
