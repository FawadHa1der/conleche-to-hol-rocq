(** Complete direct-source recursor endpoint correspondence through the
    actual computed rule-list validator and all eleven ordered fields. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontDeclPrimitive AguaLFrontDeclEndpoints AguaLFrontDeclUniform AguaLFrontSourceDeclFields AguaLFrontSourceDeclSlots
 AguaLFrontSourceDeclValue AguaLFrontSourceDeclPrimitiveValues AguaLFrontSourceEndpointSlot AguaLFrontSourcePrimitiveLists
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanCursorIndRec.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontDeclPrimitive AguaLFrontDeclEndpoints AguaLFrontDeclUniform AguaLFrontSourceDeclFields AguaLFrontSourceDeclSlots
 AguaLFrontSourceDeclValue AguaLFrontSourceDeclPrimitiveValues AguaLFrontSourceEndpointSlot AguaLFrontSourcePrimitiveLists
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecursor.
Definition recEndpoint(name:string):=ruleListValue.
Definition recValue:=declWordValue(endpointDeclRead recEndpoint)indRecFields 2046.
Theorem rec_source_fields m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 DeclFieldsSource m(endpointDeclRead recEndpoint)indRecFields ScanCursorIndRec.fields.
Proof.
 intro Size;intro key;destruct key;cbn[declFind indRecFields boolean naturals slot endpoint keyCode ScanCursorIndRec.fields declKey declBit declReader mask slotDrop slotOf];try exact I.
 all:split;[reflexivity|split;[lia|]].
 all:try(first[apply number_slot_source|apply bool_slot_source|apply list_slot_source];exact Size).
 apply endpoint_slot_source;[exact Size|apply rule_list_reader_source;exact Size].
Qed.
Local Opaque word byte U W declWordValue.
Theorem rec_source_value m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 recValue m index=W(Z.of_nat(readerEnd(ScanCursorIndRec.scanIndRec(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;unfold recValue;rewrite ScanCursorIndRec.generic,mapped_endpoint.
 exact(decl_word_source IndRecRec m(endpointDeclRead recEndpoint)indRecFields ScanCursorIndRec.fields 2046
  (mkIndRecRec(mkCVRec 0 [] 0)false false 0 0 0 0 [])index(rec_source_fields m Size)
  (endpoint_slot_progress recEndpoint indRecFields m)Size ltac:(lia)).
Qed.
End AguaLFrontSourceRecursor.
Print Assumptions AguaLFrontSourceRecursor.rec_source_value.
