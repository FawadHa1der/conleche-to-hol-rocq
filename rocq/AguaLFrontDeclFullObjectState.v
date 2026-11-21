(** One synchronized invariant for every original declaration object slot:
    core IDs, the typed parameter-list pointer, hints, and accepted flags. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL Scan ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontInputList AguaLFrontDeclCorePayload AguaLFrontDeclCoreFields AguaLFrontDeclCoreObjectState
 AguaLFrontDeclMetadataPayload AguaLFrontSourceObjectPrefix.
Import ListNotations X64Words AguaL ScanTypes ScanCursorResult ScanCursorObject
 AguaLFrontInputList AguaLFrontDeclCorePayload AguaLFrontDeclCoreFields AguaLFrontDeclCoreObjectState
 AguaLFrontDeclMetadataPayload AguaLFrontSourceObjectPrefix.
Unset Implicit Arguments.
Module AguaLFrontDeclFullObjectState.
Definition localDeclMetadata s:=DeclMetadata(locals s 6%nat)(locals s 7%nat)(locals s 8%nat).
Definition FullObjectPayload m kind seen core metadata source:=
 DeclCorePayload m(ordinaryParamBit kind)seen core source/\DeclMetadataPayload kind metadata source.
Definition FullObjectPost kind m result ending signal final:=match signal with
 |Returned values=>hd(W 0)values=W(Z.of_nat ending)/\exists seen,
   Nat.land seen(ordinaryRequired kind)=ordinaryRequired kind/\
   FullObjectPayload m kind seen(declCoreSlots values)(declMetadataSlots values)result
 |Normal=>exists i seen next,CoreObjectFrame m i false final/\
   FullObjectPayload m kind seen(localDeclCore final)(localDeclMetadata final)next/\
   successOnly(scanLoop(ordinaryFields kind)(ordinaryRequired kind)(frontInput m)i false seen next)=Some(result,ending)
 |Broke=>False end.
Lemma full_object_initial kind m:
 FullObjectPayload m kind 0 declCoreInitial declMetadataInitial Scan.initialDecl.
Proof.
 split;[apply decl_core_initial;exact(proj1(ordinary_parameter_required kind))|apply declaration_metadata_initial].
Qed.
End AguaLFrontDeclFullObjectState.
Print Assumptions AguaLFrontDeclFullObjectState.full_object_initial.
