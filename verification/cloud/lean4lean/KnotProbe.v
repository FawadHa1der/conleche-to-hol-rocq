(** The full inference slot of the source replacement knot.
    The proof only unfolds four calls. No need to materialize 2^62.
    It does not assert failure in every declarative or machine semantics. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel.
From ConLeche Require Import Syntax BlockInstall CoreReduction CoreKnot.
From Joint Require Import UniverseBridge.
Import BlockInstallation.

Definition con_identity_at (u : VLevel) :=
  EApp (ELam (ESort (con u)) (EBVar 0)) (ESort (con (VLParam 0))).
Definition probe_calls mode n :=
  CoreKnot.pureKnot mode (S (S (S (S n)))).

Theorem knot_application mode n :
  CoreReduction.infer (probe_calls mode n) Env_empty 0 (con_identity_at right_level)
    = fail Invalid ParameterMismatch.
Proof. reflexivity. Qed.

Theorem knot_controls mode n :
  CoreReduction.infer (probe_calls mode n) Env_empty 0 (con_identity_at left_level)
    = ret (ESort (con left_level)) /\
  CoreReduction.infer (probe_calls mode n) Env_empty 0 (con_identity_at VLZero)
    = fail Invalid ParameterMismatch.
Proof. split; reflexivity. Qed.

(** The lighter lane deliberately omits argument conversion. Weak-head
    reduction also succeeds. Neither is a substitute for a typing result. *)
Theorem knot_unchecked mode n :
  CoreReduction.inferIO (probe_calls mode n) Env_empty 0 (con_identity_at right_level)
    = ret (ESort (con right_level)) /\
  CoreReduction.whnf (probe_calls mode n) Env_empty 0 (con_identity_at right_level)
    = ret (ESort (con (VLParam 0))).
Proof. split; reflexivity. Qed.

Print Assumptions knot_application.
Print Assumptions knot_controls.
Print Assumptions knot_unchecked.
