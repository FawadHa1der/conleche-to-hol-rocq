(** A faster synthesis front end. Test for literal equality on validated
    types at the conversion boundary. On timeouts probe geometrically
    increasing depths. A bounded prefix of these probes computes directly
    in Rocq, before resorting to constructive unbounded search. *)
From Stdlib Require Import Bool.
From Joint Require Import EquationsDecision EquationsSynthesis EquationsInfer
  StrengthDecSearch Injectivity.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Module FastInference.
Local Abbreviation E := venv_empty.

Fixpoint sameLevel u v :=
  match u,v with
  | VLZero, VLZero => true
  | VLSucc l, VLSucc r => sameLevel l r
  | VLMax a b, VLMax x y | VLIMax a b, VLIMax x y =>
    sameLevel a x && sameLevel b y
  | VLParam i, VLParam j => Nat.eqb i j
  | _, _ => false
  end.

Lemma sameLevel_sound {u v} : sameLevel u v = true -> u = v.
Proof.
  revert v. induction u; intros []; cbn [sameLevel]; intro h; try discriminate;
    try apply andb_true_iff in h as [ha hb]; try apply Nat.eqb_eq in h; f_equal; auto.
Qed.

(** Constants never need to be recognized here, as they are not
    typable in this signature. A miss falls back to full comparison. *)
Fixpoint same x y :=
  match x,y with
  | VBVar i, VBVar j => Nat.eqb i j
  | VSort u, VSort v => sameLevel u v
  | VApp f a, VApp g b | VLam f a, VLam g b | VForallE f a, VForallE g b =>
    same f g && same a b
  | _, _ => false
  end.

Lemma same_sound {x y} : same x y = true -> x = y.
Proof.
  revert y. induction x; intros []; cbn [same]; intro h; try discriminate;
    try apply andb_true_iff in h as [ha hb]; try apply Nat.eqb_eq in h;
    f_equal; auto using sameLevel_sound.
Qed.

Definition compare : CompareFn :=
  fun n G x y => if same x y then Some true else runGeneral n G x y.

Lemma compare_stable : CompareStable compare.
Proof.
  intros n m G x y b. unfold compare. destruct (same x y); [auto|apply runGeneral_mono].
Qed.

Lemma compare_correct : CompareCorrect compare.
Proof.
  intros U G x y wg tx ty. unfold compare. destruct (same x y) eqn:e.
  - apply same_sound in e. subst. apply settles_true. exact tx.
  - exact (runGeneral_complete wg tx ty).
Qed.

Definition attempt n U G x :=
  match contextRun compare n U G with
  | Some true => checkedInfer compare n U G x
  | Some false => reject
  | None => None
  end.

Lemma attempt_test n U G x : accepted (attempt n U G x) = validateTerm compare n U G x.
Proof.
  unfold attempt, validateTerm. destruct (contextRun compare n U G) as [[|]|]; reflexivity.
Qed.

Theorem attempt_exact {n U G x o} : attempt n U G x = Some o -> o = synthesize U G x.
Proof.
  intro run.
  pose proof (fun b => @settles_sound _ _ n b (@validateTerm_complete _ U G x compare_correct)
    (fun i j b h le => @validateTerm_stable _ i j U G x compare_stable le b h)) as valid.
  cbv beta in valid. rewrite <- attempt_test, run in valid. destruct o as [A|].
  - destruct (proj1 (valid true eq_refl) eq_refl) as [wg [T tx]].
    unfold attempt in run. destruct (contextRun compare n U G) as [[|]|]; try discriminate.
    symmetry. apply synthesize_exact. split; [exact wg|].
    exact (inferTypeRun_sound empty_injectivity wg tx (checkedInfer_erases run)).
  - symmetry. apply synthesize_reject. intro h. discriminate (proj2 (valid false eq_refl) h).
Qed.

Fixpoint budget k :=
  match k with
  | 0 => 1
  | S j => let d := budget j in d + d
  end.

Lemma budget_growth k : k < budget k.
Proof. induction k; cbn [budget]; lia. Qed.

(** This counts the depth budgets, not the running time. Each budget
    separately controls all recursive comparisons and weak-head calls. *)
Fixpoint totalDepth k :=
  match k with
  | 0 => 1
  | S j => totalDepth j + budget (S j)
  end.

Lemma totalDepth_exact k : S (totalDepth k) = budget (S k).
Proof. induction k; cbn [totalDepth budget] in *; lia. Qed.

Lemma eventually U G x start :
  exists i, has_answer (fun j => attempt (budget (start+j)) U G x) i.
Proof.
  destruct (@validateTerm_complete _ U G x compare_correct) as [b [k [run _]]].
  exists k. specialize (run (budget (start+k)) ltac:(pose proof (budget_growth (start+k)); lia)).
  rewrite <- attempt_test in run. unfold has_answer.
  destruct (attempt (budget (start+k)) U G x); [exact I|discriminate].
Qed.

Definition search U G x start :=
  proj1_sig (search_answer (r:=fun j => attempt (budget (start+j)) U G x)
    (eventually U G x start)).

Fixpoint infer (rounds start U : nat) G x :=
  match rounds with
  | 0 => search U G x start
  | S next =>
    match attempt (budget start) U G x with
    | Some result => result
    | None => infer next (S start) U G x
    end
  end.

Theorem infer_exact rounds start U G x : infer rounds start U G x = synthesize U G x.
Proof.
  revert start. induction rounds as [|k ih]; intro start; cbn [infer].
  - unfold search. destruct (search_answer (r:=fun j => attempt (budget (start+j)) U G x) (eventually U G x start)) as [o [n h]]. exact (attempt_exact h).
  - destruct (attempt (budget start) U G x) as [o|] eqn:h; [exact (attempt_exact h)|apply ih].
Qed.

Definition fast_synthesize U G x := infer 8 0 U G x.

Theorem fast_synthesize_exact U G x : fast_synthesize U G x = synthesize U G x.
Proof. apply infer_exact. Qed.

Print Assumptions compare_correct.
Print Assumptions attempt_exact.
Print Assumptions totalDepth_exact.
Print Assumptions fast_synthesize_exact.
End FastInference.
