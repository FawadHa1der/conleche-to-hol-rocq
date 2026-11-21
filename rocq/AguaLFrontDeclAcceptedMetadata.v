(** Full source metadata is discharged by the actual successful classifier.
    In particular, no sentinel or arbitrary regular-height witness survives. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax ScanTypes X64Words AguaLFrontSourcePayloadNatural
 AguaLFrontDeclCoreFields AguaLFrontDeclMetadataSource AguaLFrontHintPayloadSource
 AguaLFrontDeclStringSource AguaLFrontDeclKindAccepted AguaLFrontDeclClassifierShape
 AguaLFrontDeclRoutingPayload AguaLFrontDeclRecordKind.
Import ListNotations ScanTypes X64Words AguaLFrontSourcePayloadNatural AguaLFrontDeclCoreFields
 AguaLFrontDeclMetadataSource AguaLFrontHintPayloadSource AguaLFrontDeclStringSource
 AguaLFrontDeclKindAccepted AguaLFrontDeclClassifierShape AguaLFrontDeclRoutingPayload AguaLFrontDeclRecordKind.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclAcceptedMetadata.
Definition hintOfRecord h:=match h with HRAbbrev=>HintAbbrev|HROpaque=>HintOpaque|HRRegular n=>HintRegular n end.
Definition HintWords hint height h:=match h with
 |HintAbbrev=>hint=W 1|HintOpaque=>hint=W 2|HintRegular n=>hint=W 3/\Z.to_nat(U height)=n end.
Definition QuotientWords code q:=match q with QType=>code=W 1|QCtor=>code=W 2|QLift=>code=W 3|QInd=>code=W 4|QSound=>False end.
Inductive ClassifiedMetadata(hint height:word):DeclRec->list word->Prop:=
| ClassifiedAxiom cv:ClassifiedMetadata hint height(DRAx cv false)[W 1;W 0]
| ClassifiedDefinition cv v h:HintWords hint height(hintOfRecord h)->
 ClassifiedMetadata hint height(DRDef cv v h(bytes "safe"))[W 2;hint]
| ClassifiedTheorem cv v:ClassifiedMetadata hint height(DRThm cv v)[W 3;W 0]
| ClassifiedOpaque cv v:ClassifiedMetadata hint height(DROpaque cv v false)[W 4;W 0]
| ClassifiedQuotient cv text code q:QuotientWords code q->
 text=(match q with QType=>bytes "type"|QCtor=>bytes "ctor"|QLift=>bytes "lift"|QInd=>bytes "ind"|QSound=>bytes "sound" end)->
 ClassifiedMetadata hint height(DRQuot cv text)[W 5;code].
Lemma accepted_hint hint height h:
 HintPayload[hint;height]h->(U hint=3->height<>W 18446744073709551615)->HintWords hint height(hintOfRecord h).
Proof.
 destruct h;cbn[HintPayload hintOfRecord HintWords].
 - intros Equal _;injection Equal as Hint Height;exact Hint.
 - intros Equal _;injection Equal as Hint Height;exact Hint.
 - intros[value[Equal Natural]]Allowed;injection Equal as Hint Height;subst hint height.
   split;[reflexivity|apply Natural,Allowed;reflexivity].
Qed.
Theorem classified_metadata kind n ps ty value hint height flags record values:
 OrdinaryRecordKind kind record->
 DeclarationMetadataPayload[ordinaryTag kind;n;ps;ty;value;hint;height;flags]record->
 DeclKindAccepted(ordinaryTag kind)hint height flags values->ClassifiedMetadata hint height record values.
Proof.
 destruct kind;destruct record as[cv unsafe|cv v h safety|cv v|cv v unsafe|cv text|tys cts rcs];
 cbn[OrdinaryRecordKind];intro Kind;try contradiction;intros Metadata Accepted;
 cbn[ordinaryTag DeclarationMetadataPayload nth]in *.
 - destruct(decl_classifier_axiom hint height flags values Accepted)as[Values Flag];subst values.
   rewrite Flag in Metadata;destruct unsafe;[apply(f_equal U)in Metadata;change(0=1)in Metadata;lia|constructor].
 - destruct(decl_classifier_definition hint height flags values Accepted)as[Values[Flag[Bounds Height]]];subst values.
   destruct Metadata as[Hint Safety];rewrite Flag in Safety;specialize(Safety eq_refl);subst safety.
   constructor;apply accepted_hint;assumption.
 - rewrite(decl_classifier_theorem hint height flags values Accepted);constructor.
 - destruct(decl_classifier_opaque hint height flags values Accepted)as[Values Flag];subst values.
   rewrite Flag in Metadata;destruct unsafe;[apply(f_equal U)in Metadata;change(0=1)in Metadata;lia|constructor].
 - destruct(decl_classifier_quotient hint height flags values Accepted)as[Values Bounds];subst values.
   specialize(Metadata Bounds);destruct Metadata as[[Code Text]|[[Code Text]|[[Code Text]|[Code Text]]]];
   subst flags text;[eapply ClassifiedQuotient with(q:=QType)|eapply ClassifiedQuotient with(q:=QCtor)|
   eapply ClassifiedQuotient with(q:=QLift)|eapply ClassifiedQuotient with(q:=QInd)];reflexivity.
Qed.
End AguaLFrontDeclAcceptedMetadata.
Print Assumptions AguaLFrontDeclAcceptedMetadata.classified_metadata.
