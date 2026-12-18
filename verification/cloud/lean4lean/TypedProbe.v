(** A universe comparison under a binder and an application.
    Only p is free (a universe parameter). The term environment is empty.
    The declarative derivation and concrete checker runs are independent. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping.
From LeanPort Require Syntax Checker.
From Joint Require Import UniverseBridge.
Import ListNotations.

Definition small_sort := VSort (VLParam 0).
Definition identity_at (u : VLevel) :=
  VApp (VLam (VSort u) (VBVar 0)) small_sort.

Theorem identity_beta E u :
  vlevel_wf 1 u ->
  (con_check left_level u = Some true \/
   (exists fuel, lean_check fuel left_level u = L.Accept true)) ->
  VIsDefEq E 1 [] (identity_at u) small_sort (VSort u).
Proof.
  intros hw he.
  assert (hp : vlevel_wf 1 (VLParam 0)) by (repeat constructor).
  pose proof (@sort_rule E 1 [] left_level u hp hw he) as hc.
  pose proof (@VHasType_sort E 1 [] (VLParam 0) hp) as ha.
  pose proof (@VDF_defeqDF E 1 [] small_sort small_sort
    (VSort left_level) (VSort u) (VLSucc left_level) hc ha) as harg.
  assert (hb : VHasType E 1 [VSort u] (VBVar 0) (VSort u)).
  { apply VDF_bvar. exact (@VLookupZero (VSort u) []). }
  exact (@VDF_beta E 1 [] (VSort u) (VBVar 0) small_sort (VSort u) hb harg).
Qed.

Corollary typed_beta_witness E :
  VHasType E 1 [] (identity_at right_level) (VSort right_level) /\
  VIsDefEq E 1 [] (identity_at right_level) small_sort (VSort right_level).
Proof.
  assert (hb : VIsDefEq E 1 [] (identity_at right_level) small_sort (VSort right_level)).
  { apply identity_beta.
    - repeat constructor.
    - right. exists 7. exact (proj1 (proj2 different_verdicts)). }
  split; [eapply VIsDefEq_refl_l | ]; exact hb.
Qed.

Definition lean_identity_at (u : VLevel) :=
  L.EApp (L.ELam L.NameAnon L.BDefault (L.ESort (lean u)) (L.EBVar 0))
    (L.ESort (lean (VLParam 0))).

(** The checker compares domain against inferred type, in the reverse
    argument order from the comparator example in UniverseBridge. *)
Theorem lean_application :
  Checker.infer 9 [] [lkey 0] L.empty_context (lean_identity_at right_level)
    = L.Accept (L.ESort (lean right_level)) /\
  Checker.check 9 [] [lkey 0] L.empty_context (lean_identity_at right_level)
    (L.ESort (lean right_level)) = L.Accept tt.
Proof. split; reflexivity. Qed.

Theorem lean_controls :
  Checker.infer 9 [] [lkey 0] L.empty_context (lean_identity_at left_level)
    = L.Accept (L.ESort (lean left_level)) /\
  Checker.infer 9 [] [lkey 0] L.empty_context (lean_identity_at VLZero)
    = L.Reject L.TypeMismatch.
Proof. split; reflexivity. Qed.

Print Assumptions identity_beta.
Print Assumptions typed_beta_witness.
Print Assumptions lean_application.
Print Assumptions lean_controls.
