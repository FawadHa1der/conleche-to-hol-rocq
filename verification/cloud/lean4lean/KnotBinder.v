(** Exact agreement of executable and relational ConLeche acceptance on
    this term family. Exhaustion stays distinct from a negative answer. *)
From ConLeche Require Import Syntax LevelCompare Kernel BlockInstall CoreLiterals
  CoreReduction CoreDefEq CoreKnot.
From Joint Require Import KernelBinder.
Import UniverseCompare BlockInstallation.
Unset Implicit Arguments.

Local Lemma accepts_swap u v :
  acceptEquiv u v = true -> acceptEquiv v u = true.
Proof.
  rewrite !acceptEquiv_true. unfold isEquiv.
  destruct (Level_eqb u v) eqn:he.
  - apply Level_eqb_eq in he. subst. rewrite Level_eqb_refl. auto.
  - destruct (Level_eqb v u); [auto|].
    destruct (Level_eqb (Level_simplify u) (Level_simplify v)) eqn:hs.
    + apply Level_eqb_eq in hs. rewrite hs, Level_eqb_refl. auto.
    + destruct (Level_eqb (Level_simplify v) (Level_simplify u)); [auto|].
      destruct (leq u v) as [[|]|], (leq v u) as [[|]|]; cbn [andThen];
        try discriminate; auto.
Qed.

Local Lemma sort_step mode r E u v :
  CoreDefEq.defeqBody mode r E 1 (ESort v) (ESort u) =
  liftFueled UniverseMismatch (isEquiv v u).
Proof.
  unfold CoreDefEq.defeqBody, CoreDefEq.quickDefEq.
  destruct (CoreLiterals.eqExpr (ESort v) (ESort u)) eqn:he.
  - apply CoreLiterals.eqExpr_true in he. inversion he; subst.
    rewrite isEquiv_refl. reflexivity.
  - destruct (isEquiv v u) as [[|]|]; reflexivity.
Qed.

Definition run_binder mode n E u v :=
  CoreReduction.infer (CoreKnot.pureKnot mode (S (S (S (S (S n)))))) E 0
    (kernel_binder u v).

Theorem knot_binder_case mode n E u v :
  run_binder mode n E u v =
  match isEquiv v u with
  | Some true => ret (EForall (ESort v) (ESort u))
  | Some false => fail Invalid ParameterMismatch
  | None => fail Exhausted UniverseMismatch
  end.
Proof.
  change (run_binder mode n E u v) with
    (bind (bind (bind (CoreDefEq.defeqBody mode (CoreKnot.pureKnot mode (S (S n)))
                         E 1 (ESort v) (ESort u))
             (fun ok => guard ok Invalid ParameterMismatch))
             (fun _ => ret (ESort u)))
             (fun bt => ret (EForall (ESort v) (abstract1 bt 0 0)))).
  rewrite sort_step. destruct (isEquiv v u) as [[|]|]; reflexivity.
Qed.

Theorem knot_binder_relational mode n E G u v :
  (exists T, run_binder mode n E u v = ret T) <->
  (exists T, Infer E G (kernel_binder u v) T).
Proof.
  rewrite kernel_binder_iff, knot_binder_case. split.
  - intros [T h]. left. apply acceptEquiv_true.
    destruct (isEquiv v u) as [[|]|]; try discriminate; reflexivity.
  - intros [h|h]; [|apply accepts_swap in h];
      apply acceptEquiv_true in h; rewrite h; eexists; reflexivity.
Qed.

Print Assumptions knot_binder_case.
Print Assumptions knot_binder_relational.
