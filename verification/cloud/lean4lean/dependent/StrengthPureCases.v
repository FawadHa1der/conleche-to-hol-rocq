(** Literal traces for the pure checker. The opaque and transparent
    declarations in each pair share their body and type. *)
From Stdlib Require Import String.
From Joint Require Import StrengthPure.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Module PureCases.
Definition u := VLParam 0.
Definition v := VLSucc VLZero.
Definition prop := VSort VLZero.
Definition universe := VSort v.
Definition idTy := VForallE (VSort u) (VForallE (VBVar 0) (VBVar 1)).
Definition idTm := VLam (VSort u) (VLam (VBVar 0) (VBVar 0)).
Definition idName := NameStr NameAnon "id".
Definition idDecl := Build_VDefVal (Build_VConstVal (Build_VConstant 1 idTy) idName) idTm.
Definition idApplication :=
  VApp (VApp (VConst idName [v]) prop) (VBVar 0).
Definition idTrace := [VDDef idDecl].
Definition opaqueIdTrace := [VDOpaque idDecl].

(** The type variable of [id] is instantiated with Prop, then a local
    proposition is supplied. Only the transparent application computes. *)
Example id_converts :
  pureDefEqRun idTrace 10 0 [prop] idApplication (VBVar 0) prop = Some true.
Proof. vm_compute. reflexivity. Qed.

Example opaque_id_neutral :
  pureDefEqRun opaqueIdTrace 10 0 [prop] idApplication (VBVar 0) prop = Some false.
Proof. vm_compute. reflexivity. Qed.

Example wrong_annotation :
  pureCheckRun idTrace 10 0 [prop] idApplication universe = Some false.
Proof. vm_compute. reflexivity. Qed.

(** A phantom parameter is absent from both body and type. Its
    instances still distinguish opaque constants at a common type. *)
Definition tag := NameStr NameAnon "tag".
Definition tagDecl := Build_VDefVal (Build_VConstVal (Build_VConstant 1 universe) tag) prop.
Definition transparent := [VDDef tagDecl].
Definition opaque := [VDOpaque tagDecl].
Definition tagAt l := VConst tag [l].

Example transparent_phantom :
  pureDefEqRun transparent 10 0 [] (tagAt VLZero) (tagAt v) universe = Some true.
Proof. vm_compute. reflexivity. Qed.

Example opaque_phantom :
  pureDefEqRun opaque 10 0 [] (tagAt VLZero) (tagAt v) universe = Some false.
Proof. vm_compute. reflexivity. Qed.

Example semantic_instances :
  pureDefEqRun opaque 10 1 [] (tagAt (VLMax VLZero u)) (tagAt u) universe = Some true.
Proof. vm_compute. reflexivity. Qed.

(** The occurrence guard survives delta elimination, including in
    types embedded in the context. *)
Example missing_instance :
  pureTermRun transparent 10 0 [] (VConst tag []) = Some false.
Proof. vm_compute. reflexivity. Qed.

Example hidden_bad_level :
  pureCtxRun transparent 10 0 [tagAt u] = Some false.
Proof. vm_compute. reflexivity. Qed.

(** Both definitions are proofs of [forall P : Prop, P -> P].
    Opaqueness does not block the proof-irrelevance rule. *)
Definition pidDecl := Build_VDefVal
  (Build_VConstVal (Build_VConstant 0 (vinstL [VLZero] idTy)) idName)
  (vinstL [VLZero] idTm).
Example irrelevant_opaque :
  pureDefEqRun [VDOpaque pidDecl] 10 0 [] (VConst idName [])
    (vdv_value pidDecl) (vdv_type pidDecl) = Some true.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions id_converts.
Print Assumptions opaque_id_neutral.
Print Assumptions transparent_phantom.
Print Assumptions opaque_phantom.
Print Assumptions semantic_instances.
Print Assumptions hidden_bad_level.
Print Assumptions irrelevant_opaque.
End PureCases.
