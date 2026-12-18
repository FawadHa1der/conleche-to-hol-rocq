(** End-to-end reflection, including all declaration checks.
    In particular the first two theorems construct the environment
    existentially and prove both positive and negative statements in
    LeanPort's own typed conversion relation. *)
From Stdlib Require Import String.
From Joint Require Import StrengthQuery StrengthPureCases.
Import ListNotations PureCases.
Set Implicit Arguments.
Unset Strict Implicit.

Module QueryCases.
Definition other := NameStr NameAnon "other".
Definition hidden := Build_VDefVal (Build_VConstVal (Build_VConstant 1 idTy) other) idTm.
Definition hiddenApplication :=
  VApp (VApp (VConst other [v]) prop) (VBVar 0).
Definition ids := [VDOpaque hidden; VDDef idDecl].

Theorem opaque_vs_transparent :
  exists E, VEnvDeclsWF ids E /\ VCtxWF E 0 [prop] /\
    VIsDefEq E 0 [prop] idApplication (VBVar 0) prop /\
    VHasType E 0 [prop] hiddenApplication prop /\
    ~ VIsDefEq E 0 [prop] hiddenApplication (VBVar 0) prop.
Proof.
  assert (pos : queryRun ids 12 0 [prop] (ConvertAt idApplication (VBVar 0) prop)
                = Some true) by (vm_compute; reflexivity).
  assert (ty : queryRun ids 12 0 [prop] (CheckAt hiddenApplication prop)
                = Some true) by (vm_compute; reflexivity).
  assert (neg : queryRun ids 12 0 [prop] (ConvertAt hiddenApplication (VBVar 0) prop)
                = Some false) by (vm_compute; reflexivity).
  destruct (proj1 (queryRun_exact pos) eq_refl) as [ok [E [hist [wg h]]]].
  exists E. exact (conj hist (conj wg (conj h
    (conj (proj2 (queryRun_result ty hist)) (queryRun_refutes ok neg hist wg))))).
Qed.

Theorem universe_instances :
  exists E, VEnvDeclsWF opaque E /\
    VIsDefEq E 1 [] (tagAt (VLMax u VLZero)) (tagAt u) universe /\
    ~ VIsDefEq E 1 [] (tagAt u) (tagAt VLZero) universe.
Proof.
  assert (pos : queryRun opaque 12 1 []
    (ConvertAt (tagAt (VLMax u VLZero)) (tagAt u) universe) = Some true)
    by (vm_compute; reflexivity).
  assert (neg : queryRun opaque 12 1 []
    (ConvertAt (tagAt u) (tagAt VLZero) universe) = Some false)
    by (vm_compute; reflexivity).
  destruct (proj1 (queryRun_exact pos) eq_refl) as [ok [E [hist [wg h]]]].
  exists E. exact (conj hist (conj h (queryRun_refutes ok neg hist wg))).
Qed.

(** Even a query with no dependency on the bad declaration is rejected. *)
Example duplicate_name :
  queryRun [VDDef idDecl; VDDef idDecl] 12 0 [] CheckContext = Some false.
Proof. vm_compute. reflexivity. Qed.

Definition malformed := Build_VDefVal (vdv_const idDecl) (VBVar 0).
Example bad_declaration :
  queryRun [VDDef malformed] 12 0 [] (CheckTerm prop) = Some false.
Proof. vm_compute. reflexivity. Qed.

Theorem no_malformed_trace : ~ exists E, VEnvDeclsWF [VDDef malformed] E.
Proof.
  intros [E h]. assert (ok : Forall supportedDecl [VDDef malformed]) by (constructor; constructor).
  exact (queryRun_refutes ok bad_declaration h I
    (ex_intro _ universe (VHasType_sort E 0 [] VLZero I))).
Qed.

(** Axioms are permitted, including inconsistent ones. The checker
    verifies typing, not logical consistency. This term instantiates
    the global proof of falsehood at an arbitrary local proposition. *)
Definition bottom := VForallE prop (VBVar 0).
Definition impossible := NameStr NameAnon "inconsistent".
Definition inconsistent := VDAxiom (Build_VConstVal (Build_VConstant 0 bottom) impossible).
Definition magic := VApp (VConst impossible []) (VBVar 0).

Theorem assumptions_are_not_consistency :
  exists E, VEnvDeclsWF [inconsistent] E /\
    VCtxWF E 0 [prop] /\ VHasType E 0 [prop] magic (VBVar 0).
Proof.
  assert (pos : queryRun [inconsistent] 12 0 [prop]
    (CheckAt magic (VBVar 0)) = Some true) by (vm_compute; reflexivity).
  exact (proj2 (proj1 (queryRun_exact pos) eq_refl)).
Qed.

Print Assumptions opaque_vs_transparent.
Print Assumptions universe_instances.
Print Assumptions no_malformed_trace.
Print Assumptions assumptions_are_not_consistency.
End QueryCases.
