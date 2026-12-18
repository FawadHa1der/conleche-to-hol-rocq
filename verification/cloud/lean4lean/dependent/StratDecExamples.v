(** Executable regression cases for separately typed terms. Raw
    computation tests include proof erasure, type mismatch, dependent
    eta, unequal neutral arguments and universe parameter equivalence. *)
From Joint Require Import StratDecGeneral.
Import ListNotations.
Module ConversionExamples.
Definition prop := VSort VLZero.
Definition ty := VSort (VLSucc VLZero).
Definition z := VBVar 0.
Definition w := VBVar 1.

(* f : (A : Type) -> A -> A. The result type of f A mentions A. *)
Definition poly := VForallE ty (VForallE z w).
Definition long := VLam ty (VLam z (VApp (VApp (VBVar 2) w) z)).

Example dependent_eta_true :
  runGeneral 8 [poly] long z = Some true.
Proof. vm_compute. reflexivity. Qed.

(* Two independent proofs of the same proposition are interchangeable,
   even inside a neutral spine. *)
Definition proofCtx := [w; z; prop].
Definition familyCtx := VForallE (VBVar 2) ty :: proofCtx.
Example proofs_equal :
  runGeneral 8 proofCtx z w = Some true.
Proof. vm_compute. reflexivity. Qed.
Example proof_arguments_equal :
  runGeneral 8 familyCtx (VApp z w) (VApp z (VBVar 2)) = Some true.
Proof. vm_compute. reflexivity. Qed.

(* The proof shortcut must follow comparison of inferred types. *)
Definition unrelatedProofs := [VBVar 2; z; prop; prop].
Example proofs_distinct_types :
  runGeneral 8 unrelatedProofs z w = Some false.
Proof. vm_compute. reflexivity. Qed.

Definition functionCtx := [VForallE prop ty; prop; prop].
Example distinct_arguments :
  runGeneral 8 functionCtx (VApp z w) (VApp z (VBVar 2)) = Some false.
Proof. vm_compute. reflexivity. Qed.

Definition smallDomain := VForallE prop w.
Definition largeDomain := VForallE ty w.
Example equal_product_sorts_distinct_domain_sorts :
  runGeneral 8 [prop] smallDomain largeDomain = Some false.
Proof. vm_compute. reflexivity. Qed.

Definition idProp := VLam prop z.
Example beta_under_pi :
  runGeneral 8 [prop] (VForallE prop (VApp idProp w)) smallDomain = Some true.
Proof. vm_compute. reflexivity. Qed.

Example symbolic_level :
  runGeneral 8 [] (VSort (VLIMax (VLParam 0) (VLSucc (VLParam 1))))
                 (VSort (VLMax (VLParam 0) (VLSucc (VLParam 1)))) = Some true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions dependent_eta_true.
Print Assumptions proofs_equal.
Print Assumptions proof_arguments_equal.
Print Assumptions proofs_distinct_types.
Print Assumptions distinct_arguments.
Print Assumptions equal_product_sorts_distinct_domain_sorts.
Print Assumptions beta_under_pi.
Print Assumptions symbolic_level.
End ConversionExamples.
