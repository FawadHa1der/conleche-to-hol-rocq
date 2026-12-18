(** Validating arbitrary contexts and expressions. Each binder is checked
    in its tail context before use. In particular a malformed tail rules
    out the whole judgment without requiring convergence in that tail. *)
From Joint Require Export StratDecSpec EquationsCheck EquationsChecker.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition accepted {A} (ans : Answer A) : option bool :=
  match ans with
  | Some (Some _) => Some true
  | Some None => Some false
  | None => None
  end.

Lemma above_accepted {A} {a b : Answer A} :
  Above a b -> Above (accepted a) (accepted b).
Proof.
  intro h. destruct a as [x|]; [rewrite (h _ eq_refl); apply above_same|].
  intros p hp. discriminate.
Qed.

Lemma above_optAnd {a b x y} :
  Above a b -> Above x y -> Above (optAnd a x) (optAnd b y).
Proof.
  intros h k. destruct a as [[|]|]; [rewrite (h _ eq_refl); apply k|
    rewrite (h _ eq_refl); apply above_same|intros p hp; discriminate].
Qed.

Lemma decides_accept {A} {r : nat -> Answer A} {yes : A -> Prop} :
  Decides r yes (~ exists x, yes x) ->
  Settles (fun n => accepted (r n)) (exists x, yes x).
Proof.
  intros [[a|] [k [h run]]].
  - exists true, k. split.
    + intros n le. now rewrite (run n le).
    + split; [intro; now exists a|reflexivity].
  - exists false, k. split.
    + intros n le. now rewrite (run n le).
    + split; [discriminate|tauto].
Qed.

Fixpoint contextRun (c : CompareFn) (n U : nat) (G : list VExpr) : option bool :=
  match G with
  | [] => Some true
  | A :: G' => optAnd (contextRun c n U G') (accepted (checkedAsType c n U G' A))
  end.

Theorem contextRun_complete {c U G} :
  CompareCorrect c -> Settles (fun n => contextRun c n U G) (VCtxWF venv_empty U G).
Proof.
  intro correct. induction G as [|A G ih]; cbn [contextRun VCtxWF].
  - now apply settles_true.
  - apply settles_and; [exact ih|]. intro wg.
    exact (decides_accept (@checkedAsType_complete c correct U G A wg)).
Qed.

Theorem contextRun_stable {c n m U G} :
  CompareStable c -> n <= m -> Above (contextRun c n U G) (contextRun c m U G).
Proof.
  intros stable le. induction G as [|A G ih]; cbn [contextRun].
  - apply above_same.
  - apply above_optAnd; [exact ih|]. apply above_accepted.
    exact (checkedAsType_stable stable le).
Qed.

Definition validateTerm c n U G x :=
  optAnd (contextRun c n U G) (accepted (checkedInfer c n U G x)).

Definition validateType c n U G x :=
  optAnd (contextRun c n U G) (accepted (checkedAsType c n U G x)).

Theorem validateTerm_complete {c U G x} :
  CompareCorrect c -> Settles (fun n => validateTerm c n U G x)
    (VCtxWF venv_empty U G /\ VExprWF venv_empty U G x).
Proof.
  intro correct. apply settles_and; [exact (contextRun_complete correct)|].
  intro wg. exact (decides_accept (@checkedInfer_complete c correct U G x wg)).
Qed.

Theorem validateType_complete {c U G x} :
  CompareCorrect c -> Settles (fun n => validateType c n U G x)
    (VCtxWF venv_empty U G /\ VIsType venv_empty U G x).
Proof.
  intro correct. apply settles_and; [exact (contextRun_complete correct)|].
  intro wg. exact (decides_accept (@checkedAsType_complete c correct U G x wg)).
Qed.

Theorem validateTerm_stable {c n m U G x} :
  CompareStable c -> n <= m -> Above (validateTerm c n U G x) (validateTerm c m U G x).
Proof.
  intros stable le. apply above_optAnd; [exact (contextRun_stable stable le)|].
  apply above_accepted. exact (checkedInfer_stable stable le).
Qed.

Theorem validateType_stable {c n m U G x} :
  CompareStable c -> n <= m -> Above (validateType c n U G x) (validateType c m U G x).
Proof.
  intros stable le. apply above_optAnd; [exact (contextRun_stable stable le)|].
  apply above_accepted. exact (checkedAsType_stable stable le).
Qed.

Print Assumptions contextRun_complete.
Print Assumptions contextRun_stable.
Print Assumptions validateTerm_complete.
Print Assumptions validateType_complete.
