(** Definition and quotient validator source endpoints, through the actual
    computed hints and string children and all concrete ordered source slots. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontDeclPrimitive AguaLFrontDeclEndpoints AguaLFrontDeclUniform AguaLFrontHintsCode AguaLFrontSourceScanStringReadout
 AguaLFrontSourceDeclFields AguaLFrontSourceDeclSlots AguaLFrontSourceDeclValue AguaLFrontSourceDeclPrimitiveValues
 AguaLFrontSourceEndpointSlot AguaLFrontSourceTextHintReaders AguaLFrontSourceSubEnd
 ScanTypes Scan ScanCursorResult ScanCursorObject ScanCursorObjectReaders ScanCursorDefDecl ScanCursorQuotDecl.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontDeclPrimitive AguaLFrontDeclEndpoints AguaLFrontDeclUniform AguaLFrontHintsCode AguaLFrontSourceScanStringReadout
 AguaLFrontSourceDeclFields AguaLFrontSourceDeclSlots AguaLFrontSourceDeclValue AguaLFrontSourceDeclPrimitiveValues
 AguaLFrontSourceEndpointSlot AguaLFrontSourceTextHintReaders AguaLFrontSourceSubEnd
 ScanTypes ScanCursorResult ScanCursorObject ScanCursorObjectReaders.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceTextDecl.
Definition textEndpoint name m index:=if String.eqb name "scan_string"then sourceScanString m index else hintsValue m index.
Definition defValue:=declWordValue(endpointDeclRead textEndpoint)defFields 124.
Definition quotValue:=declWordValue(endpointDeclRead textEndpoint)quotFields 15.
Theorem def_source_fields m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 DeclFieldsSource m(endpointDeclRead textEndpoint)defFields ScanCursorDefDecl.fields.
Proof.
 intro Size;intro key;destruct key;cbn[declFind defFields boolean naturals slot endpoint keyCode ScanCursorDefDecl.fields declKey declBit declReader mask slotDrop slotOf];try exact I.
 all:split;[reflexivity|split;[lia|]].
 all:try(first[apply number_slot_source|apply bool_slot_source|apply list_slot_source];exact Size).
 all:apply endpoint_slot_source;[exact Size|].
 - exact(hints_reader_source m Size).
 - exact(string_reader_source m Size).
Qed.
Theorem quot_source_fields m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 DeclFieldsSource m(endpointDeclRead textEndpoint)quotFields ScanCursorQuotDecl.fields.
Proof.
 intro Size;intro key;destruct key;cbn[declFind quotFields boolean naturals slot endpoint keyCode ScanCursorQuotDecl.fields declKey declBit declReader mask slotDrop slotOf];try exact I.
 all:split;[reflexivity|split;[lia|]].
 all:try(first[apply number_slot_source|apply bool_slot_source|apply list_slot_source];exact Size).
 apply endpoint_slot_source;[exact Size|exact(string_reader_source m Size)].
Qed.
Local Opaque word byte U W declWordValue.
Theorem def_source_value m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 defValue m index=W(Z.of_nat(readerEnd(ScanCursorDefDecl.scanDefDecl(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;unfold defValue;rewrite ScanCursorDefDecl.generic,mapped_endpoint.
 exact(decl_word_source Scan.DeclFields m(endpointDeclRead textEndpoint)defFields ScanCursorDefDecl.fields 124
 Scan.initialDecl index(def_source_fields m Size)(endpoint_slot_progress textEndpoint defFields m)Size ltac:(lia)).
Qed.
Theorem quot_source_value m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 quotValue m index=W(Z.of_nat(readerEnd(ScanCursorQuotDecl.scanQuotDecl(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;unfold quotValue;rewrite ScanCursorQuotDecl.generic,mapped_endpoint.
 exact(decl_word_source Scan.DeclFields m(endpointDeclRead textEndpoint)quotFields ScanCursorQuotDecl.fields 15
 Scan.initialDecl index(quot_source_fields m Size)(endpoint_slot_progress textEndpoint quotFields m)Size ltac:(lia)).
Qed.
End AguaLFrontSourceTextDecl.
Print Assumptions AguaLFrontSourceTextDecl.def_source_value.
Print Assumptions AguaLFrontSourceTextDecl.quot_source_value.
