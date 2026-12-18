(** Regression cases with literal LeanPort syntax. They exercise positive,
    negative and timeout branches. [Some false] is exclusion by a proof,
    whereas [None] simply requests additional fuel. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From Joint Require Import StrengthDecide.
Import ListNotations.

Definition small := VSort VLZero.
Definition large := VSort (VLSucc VLZero).
Definition ty_id := VForallE large (VForallE (VBVar 0) (VBVar 1)).
Definition tm_id := VLam large (VLam (VBVar 0) (VBVar 0)).
Definition small_id := VLam small (VBVar 0).

(** The codomain depends on a variable two binders away. *)
Example dependent_identity :
  hasTypeRun 8 0 [] tm_id ty_id = Some true.
Proof. vm_compute. reflexivity. Qed.

Example dependent_beta :
  defEqRun 8 0 [] (VApp tm_id small) small_id (VForallE small small) = Some true.
Proof. vm_compute. reflexivity. Qed.

Example dependent_eta :
  defEqRun 8 0 [ty_id] (VLam large (VApp (VBVar 1) (VBVar 0))) (VBVar 0) ty_id
  = Some true.
Proof. vm_compute. reflexivity. Qed.

(** Two distinct assumptions p and q at a common arbitrary proposition. *)
Definition proof_ctx := [VBVar 1; VBVar 0; small].

Example proof_irrelevance :
  defEqRun 8 0 proof_ctx (VBVar 0) (VBVar 1) (VBVar 2) = Some true.
Proof. vm_compute. reflexivity. Qed.

(** Merely sharing the type [Prop] does not identify propositions. *)
Example proposition_separation :
  defEqRun 8 0 [small; small] (VBVar 0) (VBVar 1) small = Some false.
Proof. vm_compute. reflexivity. Qed.

(** Both products land in Prop but the domain levels differ. *)
Definition bottom := VForallE small (VBVar 0).
Example domain_level_mismatch :
  defEqRun 8 0 [] (VForallE small bottom) (VForallE large bottom) small = Some false.
Proof. vm_compute. reflexivity. Qed.

Example typed_timeout : hasTypeRun 0 0 [] tm_id ty_id = None.
Proof. vm_compute. reflexivity. Qed.

Example invalid_application :
  defEqURun 8 0 [] (VApp small small) (VApp small small) = Some false.
Proof. vm_compute. reflexivity. Qed.

Example invalid_universe :
  hasTypeRun 8 0 [] (VSort (VLParam 0)) large = Some false.
Proof. vm_compute. reflexivity. Qed.

Theorem domains_really_differ :
  ~ VIsDefEq venv_empty 0 [] (VForallE small bottom) (VForallE large bottom) small.
Proof.
  intro h. discriminate (proj2 (@defEqRun_exact 0 [] _ _ _ _ _ I domain_level_mismatch) h).
Qed.

Theorem dependent_eta_checked :
  VIsDefEq venv_empty 0 [ty_id]
    (VLam large (VApp (VBVar 1) (VBVar 0))) (VBVar 0) ty_id.
Proof.
  assert (wg : VCtxWF venv_empty 0 [ty_id]).
  { split; [exact I|].
    exact (@VIsDefEq_isType venv_empty 0 [] tm_id tm_id ty_id VEnvWF_empty I
      (proj1 (@hasTypeRun_exact 0 [] _ _ _ _ I dependent_identity) eq_refl)). }
  exact (proj1 (@defEqRun_exact 0 [ty_id] _ _ _ _ _ wg dependent_eta) eq_refl).
Qed.

Print Assumptions domains_really_differ.
Print Assumptions dependent_eta_checked.
