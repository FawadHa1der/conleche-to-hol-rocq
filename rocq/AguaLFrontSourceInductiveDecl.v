(** Mutual inductive declaration validation agrees with the direct source
    parser through all constructors, recursors/rules and inductive types. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontDeclPrimitive AguaLFrontDeclEndpoints AguaLFrontDeclUniform AguaLFrontSourceDeclFields AguaLFrontSourceDeclSlots
 AguaLFrontSourceDeclValue AguaLFrontSourceDeclPrimitiveValues AguaLFrontSourceEndpointSlot AguaLFrontSourcePrimitiveLists
 AguaLFrontSourceRecursorList AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanCursorIndDecl.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontDeclPrimitive AguaLFrontDeclEndpoints AguaLFrontDeclUniform AguaLFrontSourceDeclFields AguaLFrontSourceDeclSlots
 AguaLFrontSourceDeclValue AguaLFrontSourceDeclPrimitiveValues AguaLFrontSourceEndpointSlot AguaLFrontSourcePrimitiveLists
 AguaLFrontSourceRecursorList AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceInductiveDecl.
Definition indEndpoint name m index:=if String.eqb name "scan_ind_ctors"then ctorListValue m index else
 if String.eqb name "scan_ind_recs"then recListValue m index else typeListValue m index.
Definition indValue:=declWordValue(endpointDeclRead indEndpoint)indDeclFields 26.
Theorem ind_source_fields m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 DeclFieldsSource m(endpointDeclRead indEndpoint)indDeclFields ScanCursorIndDecl.fields.
Proof.
 intro Size;intro key;destruct key;cbn[declFind indDeclFields boolean naturals slot endpoint keyCode ScanCursorIndDecl.fields declKey declBit declReader mask slotDrop slotOf];try exact I.
 all:split;[reflexivity|split;[lia|]].
 all:try(first[apply number_slot_source|apply bool_slot_source|apply list_slot_source];exact Size).
 all:apply endpoint_slot_source;[exact Size|].
 - exact(ctor_list_reader_source m Size).
 - exact(rec_list_reader_source m Size).
 - exact(type_list_reader_source m Size).
Qed.
Local Opaque word byte U W declWordValue.
Theorem ind_source_value m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 indValue m index=W(Z.of_nat(readerEnd(ScanCursorIndDecl.scanIndDecl(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;unfold indValue;rewrite ScanCursorIndDecl.generic,mapped_endpoint.
 exact(decl_word_source(list IndCtorRec*list IndRecRec*list IndTypeRec)m(endpointDeclRead indEndpoint)indDeclFields
 ScanCursorIndDecl.fields 26([],[],[])index(ind_source_fields m Size)
 (endpoint_slot_progress indEndpoint indDeclFields m)Size ltac:(lia)).
Qed.
End AguaLFrontSourceInductiveDecl.
Print Assumptions AguaLFrontSourceInductiveDecl.ind_source_value.
