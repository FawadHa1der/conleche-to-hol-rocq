(** Metadata field roles are determined by the five strict declaration
    tables, rather than supplied as an interpretation of a raw flag. *)
From ConLeche Require Import Scan ScanTypes ScanCursorObject AguaLFrontDeclCoreFields
 ScanCursorAxiomDecl ScanCursorDefDecl ScanCursorThmDecl ScanCursorOpaqueDecl ScanCursorQuotDecl.
Import ScanTypes ScanCursorObject AguaLFrontDeclCoreFields.
Unset Implicit Arguments.
Module AguaLFrontDeclMetadataFields.
Definition MetadataFieldKind kind field:Prop:=match field with
 |CoreUnsafe=>kind=OrdinaryAxiom\/kind=OrdinaryOpaque
 |CoreHints|CoreSafety=>kind=OrdinaryDefinition
 |CoreQuotient=>kind=OrdinaryQuotient
 |_=>True end.
Theorem ordinary_metadata_field_kind kind key slot field:
 ordinaryFields kind key=Some slot->key=coreFieldKey field->MetadataFieldKind kind field.
Proof.
 destruct kind,field;cbn[MetadataFieldKind];intros Selected Key;try solve[auto].
 all:subst key;cbn[coreFieldKey ordinaryFields ScanCursorAxiomDecl.fields ScanCursorDefDecl.fields
  ScanCursorThmDecl.fields ScanCursorOpaqueDecl.fields ScanCursorQuotDecl.fields]in Selected;discriminate.
Qed.
End AguaLFrontDeclMetadataFields.
Print Assumptions AguaLFrontDeclMetadataFields.ordinary_metadata_field_kind.
