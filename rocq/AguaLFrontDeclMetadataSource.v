(** Complete typed source-record metadata, retaining accepted safety and
    quotient meaning and the full original reducibility hint. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL Scan ScanTypes AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource
 AguaLFrontDeclMetadataPayload AguaLFrontHintPayloadSource AguaLFrontDeclStringSource
 ScanCursorAxiomDecl ScanCursorDefDecl ScanCursorThmDecl ScanCursorOpaqueDecl ScanCursorQuotDecl.
Import ListNotations X64Words AguaL ScanTypes AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource
 AguaLFrontDeclMetadataPayload AguaLFrontHintPayloadSource AguaLFrontDeclStringSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclMetadataSource.
Definition DeclarationMetadataPayload values record:Prop:=match record with
 |DRAx _ unsafe|DROpaque _ _ unsafe=>nth 7 values(W 0)=if unsafe then W 1 else W 0
 |DRDef _ _ hints safety=>HintPayload[nth 5 values(W 0);nth 6 values(W 0)]hints/\
   (nth 7 values(W 0)=W 1->safety=ScanTypes.bytes "safe")
 |DRThm _ _=>True
 |DRQuot _ text=>1<=U(nth 7 values(W 0))<=4->QuotientText(nth 7 values(W 0))text
 |_=>False end.
Definition DeclarationPayload m values record:=
 DeclarationCorePayload m values record/\DeclarationMetadataPayload values record.
Theorem ordinary_finish_metadata kind values source:
 DeclMetadataPayload kind(declMetadataSlots values)source->
 DeclarationMetadataPayload values(ordinaryFinish kind source).
Proof.
 destruct kind;intros[Hint Flags];cbn[DeclarationMetadataPayload ordinaryFinish
  ScanCursorAxiomDecl.finish ScanCursorDefDecl.finish ScanCursorThmDecl.finish ScanCursorOpaqueDecl.finish ScanCursorQuotDecl.finish];
 first[exact Flags|split;assumption|exact I].
Qed.
End AguaLFrontDeclMetadataSource.
Print Assumptions AguaLFrontDeclMetadataSource.ordinary_finish_metadata.
