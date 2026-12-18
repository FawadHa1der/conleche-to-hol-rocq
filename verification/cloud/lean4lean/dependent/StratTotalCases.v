(** End-to-end tests on raw dependent declarations. All five global
    names, the open telescope, the term and its type are checked from
    data. The positive assertion concludes the original VHasType. *)
From Stdlib Require Import String.
From Joint Require Import StratTotal.
Import ListNotations.
Module SynthesisExamples.

Definition symbol s := NameStr NameAnon s.
Definition ref s := VConst (symbol s) [].
Definition named s T := Build_VConstVal (Build_VConstant 0 T) (symbol s).
Definition universe := VSort (VLSucc VLZero).
Definition base := ref "A".
Definition point := ref "a".
Definition alias := ref "Alias".
Definition family := ref "F".
Definition choose := ref "pick".
Definition fiber x := VApp family x.
Definition carrier := VDAxiom (named "A" universe).
Definition synonym := VDDef (Build_VDefVal (named "Alias" universe) base).
Definition ds :=
  [VDAxiom (named "pick" (VForallE base (fiber (VBVar 0))));
   VDAxiom (named "F" (VForallE alias universe));
   VDAxiom (named "a" alias);
   synonym; carrier].

Example dependent_inference :
  inferTotal ds 0 [] (VApp choose point) = Some (fiber point).
Proof. vm_compute. reflexivity. Qed.

Example dependent_typing :
  exists E, VEnvDeclsWF ds E /\
    VHasType E 0 [] (VApp choose point) (fiber point).
Proof.
  destruct (inferTotal_sound dependent_inference) as [_ [E [history [_ typed]]]].
  now exists E.
Qed.

Example open_inference :
  inferTotal ds 0 [alias] (VApp choose (VBVar 0)) = Some (fiber (VBVar 0)).
Proof. vm_compute. reflexivity. Qed.

Example restored_binder :
  inferTotal ds 0 [] (VLam alias (VApp choose (VBVar 0))) =
    Some (VForallE base (fiber (VBVar 0))).
Proof. vm_compute. reflexivity. Qed.

Example out_of_scope_slot :
  inferTotal ds 0 [] (VApp choose (VBVar 0)) = None.
Proof. vm_compute. reflexivity. Qed.

Example duplicate_rejected :
  inferTotal (carrier :: ds) 0 [] point = None.
Proof. vm_compute. reflexivity. Qed.

Example duplicate_invalid :
  ~ exists E, VEnvDeclsWF (carrier :: ds) E /\
    VExprWF E 0 [] point.
Proof.
  intros [E [history ok]].
  apply (proj1 (inferTotal_reject (carrier :: ds) 0 [] point) duplicate_rejected).
  split; [repeat constructor|]. exists E. exact (conj history (conj I ok)).
Qed.

Example malformed_value :
  inferTotal (VDDef (Build_VDefVal (named "bad" base) universe) :: ds) 0 [] point = None.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions dependent_typing.
Print Assumptions open_inference.
Print Assumptions restored_binder.
Print Assumptions out_of_scope_slot.
Print Assumptions duplicate_invalid.
Print Assumptions malformed_value.
End SynthesisExamples.
