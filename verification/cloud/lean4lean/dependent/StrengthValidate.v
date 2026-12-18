(** Extend a convergent comparison and validated synthesis to decisions on
    arbitrary raw terms. When comparing against a requested type, even
    that type is validated. A timeout never means rejection. *)
From Joint Require Import StratDecSpec EquationsCheck Injectivity.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Definition checkThen {A} (a : Answer A) (next : A -> option bool) : option bool :=
  match a with Some (Some x) => next x | Some None => Some false | None => None end.

Lemma checkThen_above {A} {a b : Answer A} {f g : A -> option bool} :
  Above a b -> (forall x, Above (f x) (g x)) ->
  Above (checkThen a f) (checkThen b g).
Proof.
  intros h k. destruct a as [[x|]|].
  - rewrite (h _ eq_refl). apply k.
  - rewrite (h _ eq_refl). apply above_same.
  - intros x hx. discriminate.
Qed.

Lemma checkThen_settles {A} {r : nat -> Answer A} {f : nat -> A -> option bool}
    {yes : A -> Prop} {no P : Prop} :
  Decides r yes no -> (no -> ~ P) ->
  (forall a, yes a -> Settles (fun n => f n a) P) ->
  Settles (fun n => checkThen (r n) (f n)) P.
Proof.
  intros [[a|] [i [h run]]] bad next.
  - destruct (next a h) as [b [j [stable ok]]]. exists b, (i+j).
    split; [|exact ok]. intros n le. rewrite (run n ltac:(lia)). apply stable. lia.
  - exists false, i. split.
    + intros n le. now rewrite (run n le).
    + split; [discriminate|intro p; exact (False_rect _ (bad h p))].
Qed.

Definition runHasType (c : CompareFn) n U G x T :=
  checkThen (checkedInfer c n U G x) (fun A =>
  checkThen (checkedAsType c n U G T) (fun _ => c n G A T)).

Definition runDefEqU (c : CompareFn) n U G x y :=
  checkThen (checkedInfer c n U G x) (fun _ =>
  checkThen (checkedInfer c n U G y) (fun _ => c n G x y)).

Definition runDefEq (c : CompareFn) n U G x y T :=
  optAnd (runHasType c n U G x T)
    (checkThen (checkedInfer c n U G y) (fun _ => c n G x y)).

Section Stability.
Context {c : CompareFn} (stable : CompareStable c).

Lemma runHasType_stable {n m U G x T b} :
  runHasType c n U G x T = Some b -> n <= m -> runHasType c m U G x T = Some b.
Proof.
  intros h le. revert b h. apply checkThen_above; [exact (checkedInfer_stable stable le)|].
  intro. apply checkThen_above; [exact (checkedAsType_stable stable le)|].
  intros _ b h. exact (@stable _ _ _ _ _ _ h le).
Qed.

Lemma runDefEqU_stable {n m U G x y b} :
  runDefEqU c n U G x y = Some b -> n <= m -> runDefEqU c m U G x y = Some b.
Proof.
  intros h le. revert b h. apply checkThen_above; [exact (checkedInfer_stable stable le)|].
  intro. apply checkThen_above; [exact (checkedInfer_stable stable le)|].
  intros _ b h. exact (@stable _ _ _ _ _ _ h le).
Qed.

Lemma runDefEq_stable {n m U G x y T b} :
  runDefEq c n U G x y T = Some b -> n <= m -> runDefEq c m U G x y T = Some b.
Proof.
  intros h le. unfold runDefEq in *.
  destruct (runHasType c n U G x T) as [[|]|] eqn:test; [| |discriminate].
  - rewrite (runHasType_stable test le). cbn [optAnd] in *.
    revert b h. apply checkThen_above; [exact (checkedInfer_stable stable le)|].
    intros _ b h. exact (@stable _ _ _ _ _ _ h le).
  - rewrite (runHasType_stable test le). exact h.
Qed.
End Stability.

From Joint Require Import EquationsChecker EmptyKernel.
Section Correctness.
Context {c : CompareFn} (correct : CompareCorrect c).

Theorem runHasType_complete {U G x T} :
  VCtxWF E U G ->
  Settles (fun n => runHasType c n U G x T) (VHasType E U G x T).
Proof.
  intro wg. unfold runHasType. eapply checkThen_settles.
  - exact (@checkedInfer_complete c correct U G x wg).
  - intros err tx. apply err. now exists T.
  - intros A ta. eapply checkThen_settles.
    + exact (@checkedAsType_complete c correct U G T wg).
    + intros err tx. exact (err (VIsDefEq_isType VEnvWF_empty wg tx)).
    + intros u tt. destruct (VIsDefEq_isType VEnvWF_empty wg ta) as [v tv].
      apply (settles_iff (@correct U G A T wg
        (ex_intro _ (VSort v) tv) (ex_intro _ (VSort u) tt))).
      split.
      * intro eq. exact (VHasType_defeqU_r VEnvWF_empty empty_injectivity wg eq ta).
      * intro tx. destruct (empty_unique wg ta tx) as [w eq]. eexists. exact eq.
Qed.

Theorem runDefEqU_complete {U G x y} :
  VCtxWF E U G ->
  Settles (fun n => runDefEqU c n U G x y) (VIsDefEqU E U G x y).
Proof.
  intro wg. unfold runDefEqU. eapply checkThen_settles.
  - exact (@checkedInfer_complete c correct U G x wg).
  - intros err [T eq]. apply err. exists T. exact (VIsDefEq_refl_l eq).
  - intros A ta. eapply checkThen_settles.
    + exact (@checkedInfer_complete c correct U G y wg).
    + intros err [T eq]. apply err. exists T. exact (VIsDefEq_refl_r eq).
    + intros B tb. exact (@correct U G x y wg (ex_intro _ A ta) (ex_intro _ B tb)).
Qed.

Theorem runDefEq_complete {U G x y T} :
  VCtxWF E U G ->
  Settles (fun n => runDefEq c n U G x y T) (VIsDefEq E U G x y T).
Proof.
  intro wg.
  assert (step : VHasType E U G x T ->
    Settles (fun n => checkThen (checkedInfer c n U G y) (fun _ => c n G x y))
      (VIsDefEqU E U G x y)).
  { intro tx. eapply checkThen_settles.
    - exact (@checkedInfer_complete c correct U G y wg).
    - intros err [R eq]. apply err. exists R. exact (VIsDefEq_refl_r eq).
    - intros B tb. exact (@correct U G x y wg (ex_intro _ T tx) (ex_intro _ B tb)). }
  apply (settles_iff (settles_and (runHasType_complete wg) step)).
  split.
  - intros [tx eq]. exact (empty_align wg tx eq).
  - intro h. exact (conj (VIsDefEq_refl_l h) (ex_intro _ T h)).
Qed.
End Correctness.

Print Assumptions runHasType_stable.
Print Assumptions runDefEqU_stable.
Print Assumptions runDefEq_stable.
Print Assumptions runHasType_complete.
Print Assumptions runDefEqU_complete.
Print Assumptions runDefEq_complete.
