(** The original declaration metadata state denotes source hints and every
    accepted safety/quotient code. Unsafe booleans retain their exact value. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL Scan ScanTypes AguaLFrontDeclCoreFields
 AguaLFrontHintPayloadSource AguaLFrontDeclStringSource.
Import ListNotations X64Words AguaL ScanTypes AguaLFrontDeclCoreFields
 AguaLFrontHintPayloadSource AguaLFrontDeclStringSource.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclMetadataPayload.
Record DeclMetadataWords:=DeclMetadata{
 declMetaHint:word;declMetaHeight:word;declMetaFlags:word}.
Definition declMetadataInitial:=DeclMetadata(W 3)(W 0)(W 0).
Definition declMetadataSlots values:=DeclMetadata(nth 5 values(W 0))(nth 6 values(W 0))(nth 7 values(W 0)).
Definition DeclarationFlagPayload kind flags source:Prop:=match kind with
 |OrdinaryAxiom|OrdinaryOpaque=>flags=if Scan.declUnsafe source then W 1 else W 0
 |OrdinaryDefinition=>flags=W 1->Scan.declSafety source=ScanTypes.bytes "safe"
 |OrdinaryQuotient=>1<=U flags<=4->QuotientText flags(Scan.declKind source)
 |OrdinaryTheorem=>True end.
Definition DeclMetadataPayload kind metadata source:Prop:=
 HintPayload[declMetaHint metadata;declMetaHeight metadata](Scan.declHints source)/\
 DeclarationFlagPayload kind(declMetaFlags metadata)source.
Lemma metadata_slots_equal values metadata:
 nth 5 values(W 0)=declMetaHint metadata->nth 6 values(W 0)=declMetaHeight metadata->
 nth 7 values(W 0)=declMetaFlags metadata->declMetadataSlots values=metadata.
Proof. destruct metadata;intros Hint Height Flags;unfold declMetadataSlots;rewrite Hint,Height,Flags;reflexivity. Qed.
Lemma declaration_flag_initial kind:DeclarationFlagPayload kind(W 0)Scan.initialDecl.
Proof.
 destruct kind;cbn[DeclarationFlagPayload Scan.initialDecl Scan.declUnsafe Scan.declSafety Scan.declKind];try reflexivity.
 - intro Equal;exfalso;vm_compute in Equal;discriminate.
 - intro Bound;change(U(W 0))with 0 in Bound;lia.
Qed.
Theorem declaration_metadata_initial kind:DeclMetadataPayload kind declMetadataInitial Scan.initialDecl.
Proof. split;[apply hint_payload_initial|apply declaration_flag_initial]. Qed.
Theorem declaration_metadata_unchanged kind metadata source next:
 Scan.declHints next=Scan.declHints source->Scan.declUnsafe next=Scan.declUnsafe source->
 Scan.declSafety next=Scan.declSafety source->Scan.declKind next=Scan.declKind source->
 DeclMetadataPayload kind metadata source->DeclMetadataPayload kind metadata next.
Proof.
 intros Hints Unsafe Safety Quotient[Hint Flags];split.
 - rewrite Hints;exact Hint.
 - destruct kind;cbn[DeclarationFlagPayload]in *;rewrite ?Unsafe,?Safety,?Quotient;exact Flags.
Qed.
Definition metadataHints hint height metadata:=DeclMetadata hint height(declMetaFlags metadata).
Definition metadataFlags flags metadata:=DeclMetadata(declMetaHint metadata)(declMetaHeight metadata)flags.
Theorem declaration_metadata_hints metadata source hint height hints:
 DeclMetadataPayload OrdinaryDefinition metadata source->HintPayload[hint;height]hints->
 DeclMetadataPayload OrdinaryDefinition(metadataHints hint height metadata)(Scan.set_declHints hints source).
Proof.
 intros[_ Flags]Hint;split;[exact Hint|exact Flags].
Qed.
Theorem declaration_metadata_safety metadata source flags text:
 DeclMetadataPayload OrdinaryDefinition metadata source->(flags=W 1->text=ScanTypes.bytes "safe")->
 DeclMetadataPayload OrdinaryDefinition(metadataFlags flags metadata)(Scan.set_declSafety text source).
Proof. intros[Hint _]Flags;split;[exact Hint|exact Flags]. Qed.
Theorem declaration_metadata_quotient metadata source flags text:
 DeclMetadataPayload OrdinaryQuotient metadata source->(1<=U flags<=4->QuotientText flags text)->
 DeclMetadataPayload OrdinaryQuotient(metadataFlags flags metadata)(Scan.set_declKind text source).
Proof. intros[Hint _]Flags;split;[exact Hint|exact Flags]. Qed.
Theorem declaration_metadata_unsafe kind metadata source(unsafe:bool):
 (kind=OrdinaryAxiom\/kind=OrdinaryOpaque)->DeclMetadataPayload kind metadata source->
 DeclMetadataPayload kind(metadataFlags(if unsafe then W 1 else W 0)metadata)(Scan.set_declUnsafe unsafe source).
Proof. intros[->| ->][Hint _];split;try exact Hint;reflexivity. Qed.
End AguaLFrontDeclMetadataPayload.
Print Assumptions AguaLFrontDeclMetadataPayload.declaration_metadata_initial.
Print Assumptions AguaLFrontDeclMetadataPayload.declaration_metadata_quotient.
