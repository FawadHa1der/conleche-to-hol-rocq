(** Original outer declaration keys and physical tags, and preservation
    of the complete object payload when the endpoint is replaced by a tag. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL ScanTypes AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource
 AguaLFrontDeclMetadataSource.
Import ListNotations X64Words AguaL ScanTypes AguaLFrontDeclCoreFields AguaLFrontDeclCoreSource AguaLFrontDeclMetadataSource.
Unset Implicit Arguments.
Module AguaLFrontDeclRoutingPayload.
Definition ordinaryKey kind:=match kind with
 |OrdinaryAxiom=>kAxiom|OrdinaryDefinition=>kDef|OrdinaryTheorem=>kThm
 |OrdinaryOpaque=>kOpaque|OrdinaryQuotient=>kQuot end.
Definition ordinaryTag kind:=match kind with
 |OrdinaryAxiom=>W 20|OrdinaryDefinition=>W 21|OrdinaryTheorem=>W 22
 |OrdinaryOpaque=>W 23|OrdinaryQuotient=>W 24 end.
Definition declarationRoutedPayload tag values:=
 [tag;nth 1 values(W 0);nth 2 values(W 0);nth 3 values(W 0);nth 4 values(W 0);
 nth 5 values(W 0);nth 6 values(W 0);nth 7 values(W 0)].
Definition declarationValueOutput tag values:=hd(W 0)values::declarationRoutedPayload tag values.
Theorem declaration_routed_payload m values tag record:
 DeclarationPayload m values record->DeclarationPayload m(declarationRoutedPayload tag values)record.
Proof.
 destruct record;cbn[DeclarationPayload DeclarationCorePayload DeclarationCVPayload
  DeclarationMetadataPayload declarationRoutedPayload nth];intro Related;exact Related.
Qed.
Lemma declaration_value_output_length tag values:List.length(declarationValueOutput tag values)=9%nat.
Proof. reflexivity. Qed.
End AguaLFrontDeclRoutingPayload.
Print Assumptions AguaLFrontDeclRoutingPayload.declaration_routed_payload.
