(** Source field-table correspondence for the emitted primitive declaration
    schemas, with concrete primitive scanner proofs at every selected slot. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontRuleSchema AguaLFrontDeclPrimitive AguaLFrontSourceDeclReadout AguaLFrontSourceDeclFields AguaLFrontSourceDeclSlots
 ScanTypes ScanCursorResult ScanCursorObjectReaders ScanCursorObject ScanCursorAxiomDecl ScanCursorThmDecl ScanCursorOpaqueDecl ScanCursorIndCtor ScanCursorIndType ScanCursorRule.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontKeyOracle AguaLFrontDeclCode AguaLFrontDeclSchemas
 AguaLFrontRuleSchema AguaLFrontDeclPrimitive AguaLFrontSourceDeclReadout AguaLFrontSourceDeclFields AguaLFrontSourceDeclSlots
 ScanTypes ScanCursorResult ScanCursorObjectReaders ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclPrimitiveSchemas.
Theorem axiom_source_fields m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 DeclFieldsSource m primitiveDeclRead axiomFields ScanCursorAxiomDecl.fields.
Proof.
 intro Size;intro key;destruct key;cbn[declFind axiomFields boolean naturals slot keyCode ScanCursorAxiomDecl.fields declKey declBit declReader mask slotDrop slotOf];try exact I.
 all:split;[reflexivity|split;[lia|]].
 all:first[apply number_slot_source|apply bool_slot_source|apply list_slot_source];exact Size.
Qed.
Theorem thm_source_fields m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 DeclFieldsSource m primitiveDeclRead thmFields ScanCursorThmDecl.fields.
Proof.
 intro Size;intro key;destruct key;cbn[declFind thmFields boolean naturals slot keyCode ScanCursorThmDecl.fields declKey declBit declReader mask slotDrop slotOf];try exact I.
 all:split;[reflexivity|split;[lia|]].
 all:first[apply number_slot_source|apply bool_slot_source|apply list_slot_source];exact Size.
Qed.
Theorem opaque_source_fields m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 DeclFieldsSource m primitiveDeclRead opaqueFields ScanCursorOpaqueDecl.fields.
Proof.
 intro Size;intro key;destruct key;cbn[declFind opaqueFields boolean naturals slot keyCode ScanCursorOpaqueDecl.fields declKey declBit declReader mask slotDrop slotOf];try exact I.
 all:split;[reflexivity|split;[lia|]].
 all:first[apply number_slot_source|apply bool_slot_source|apply list_slot_source];exact Size.
Qed.
Theorem ctor_source_fields m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 DeclFieldsSource m primitiveDeclRead indCtorFields ScanCursorIndCtor.fields.
Proof.
 intro Size;intro key;destruct key;cbn[declFind indCtorFields boolean naturals slot keyCode ScanCursorIndCtor.fields declKey declBit declReader mask slotDrop slotOf];try exact I.
 all:split;[reflexivity|split;[lia|]].
 all:first[apply number_slot_source|apply bool_slot_source|apply list_slot_source];exact Size.
Qed.
Theorem type_source_fields m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 DeclFieldsSource m primitiveDeclRead indTypeFields ScanCursorIndType.fields.
Proof.
 intro Size;intro key;destruct key;cbn[declFind indTypeFields boolean naturals slot keyCode ScanCursorIndType.fields declKey declBit declReader mask slotDrop slotOf];try exact I.
 all:split;[reflexivity|split;[lia|]].
 all:first[apply number_slot_source|apply bool_slot_source|apply list_slot_source];exact Size.
Qed.
Theorem rule_source_fields m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 DeclFieldsSource m primitiveDeclRead ruleFields ScanCursorRule.fields.
Proof.
 intro Size;intro key;destruct key;cbn[declFind ruleFields slot keyCode ScanCursorRule.fields declKey declBit declReader mask slotDrop slotOf];try exact I.
 all:split;[reflexivity|split;[lia|]].
 all:apply number_slot_source;exact Size.
Qed.
End AguaLFrontSourceDeclPrimitiveSchemas.
Print Assumptions AguaLFrontSourceDeclPrimitiveSchemas.axiom_source_fields.
