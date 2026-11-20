(** Six concrete emitted validators return the exact endpoints of their
    direct upstream source parsers. All field and reader obligations are
    discharged here; no supplied successful parser execution is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontDeclSchemas AguaLFrontRuleSchema
 AguaLFrontDeclPrimitive AguaLFrontDeclUniform AguaLFrontSourceDeclPrimitiveSchemas AguaLFrontSourceDeclValue
 AguaLFrontSourceSubEnd ScanTypes Scan ScanCursorResult ScanCursorObject
 ScanCursorAxiomDecl ScanCursorThmDecl ScanCursorOpaqueDecl ScanCursorIndCtor ScanCursorIndType ScanCursorRule.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontDeclSchemas AguaLFrontRuleSchema
 AguaLFrontDeclPrimitive AguaLFrontDeclUniform AguaLFrontSourceDeclPrimitiveSchemas AguaLFrontSourceDeclValue
 AguaLFrontSourceSubEnd ScanTypes ScanCursorResult ScanCursorObject.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceDeclPrimitiveValues.
Lemma mapped_endpoint A B(f:A->B)(r:Result A):readerEnd(mapResult f r)=readerEnd r.
Proof. destruct r;reflexivity. Qed.
Local Opaque word byte U W declWordValue.
Theorem axiom_source_value m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 declWordValue primitiveDeclRead axiomFields 15 m index=
 W(Z.of_nat(readerEnd(ScanCursorAxiomDecl.scanAxiomDecl(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;rewrite ScanCursorAxiomDecl.generic,mapped_endpoint.
 exact(decl_word_source Scan.DeclFields m primitiveDeclRead axiomFields ScanCursorAxiomDecl.fields 15 Scan.initialDecl index
  (axiom_source_fields m Size)(primitive_slot_progress axiomFields m)Size ltac:(lia)).
Qed.
Theorem thm_source_value m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 declWordValue primitiveDeclRead thmFields 30 m index=
 W(Z.of_nat(readerEnd(ScanCursorThmDecl.scanThmDecl(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;rewrite ScanCursorThmDecl.generic,mapped_endpoint.
 exact(decl_word_source Scan.DeclFields m primitiveDeclRead thmFields ScanCursorThmDecl.fields 30 Scan.initialDecl index
  (thm_source_fields m Size)(primitive_slot_progress thmFields m)Size ltac:(lia)).
Qed.
Theorem opaque_source_value m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 declWordValue primitiveDeclRead opaqueFields 62 m index=
 W(Z.of_nat(readerEnd(ScanCursorOpaqueDecl.scanOpaqueDecl(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;rewrite ScanCursorOpaqueDecl.generic,mapped_endpoint.
 exact(decl_word_source Scan.DeclFields m primitiveDeclRead opaqueFields ScanCursorOpaqueDecl.fields 62 Scan.initialDecl index
  (opaque_source_fields m Size)(primitive_slot_progress opaqueFields m)Size ltac:(lia)).
Qed.
Theorem ctor_source_value m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 declWordValue primitiveDeclRead indCtorFields 252 m index=
 W(Z.of_nat(readerEnd(ScanCursorIndCtor.scanIndCtor(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;rewrite ScanCursorIndCtor.generic,mapped_endpoint.
 exact(decl_word_source IndCtorRec m primitiveDeclRead indCtorFields ScanCursorIndCtor.fields 252 (mkIndCtorRec(mkCVRec 0 [] 0)false 0 0 None None) index
  (ctor_source_fields m Size)(primitive_slot_progress indCtorFields m)Size ltac:(lia)).
Qed.
Theorem type_source_value m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 declWordValue primitiveDeclRead indTypeFields 2046 m index=
 W(Z.of_nat(readerEnd(ScanCursorIndType.scanIndType(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;rewrite ScanCursorIndType.generic,mapped_endpoint.
 exact(decl_word_source IndTypeRec m primitiveDeclRead indTypeFields ScanCursorIndType.fields 2046 (mkIndTypeRec(mkCVRec 0 [] 0)[] false false false 0 0 0) index
  (type_source_fields m Size)(primitive_slot_progress indTypeFields m)Size ltac:(lia)).
Qed.
Theorem rule_source_value m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 declWordValue primitiveDeclRead ruleFields 7 m index=
 W(Z.of_nat(readerEnd(ScanCursorRule.scanRule(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;rewrite ScanCursorRule.generic,mapped_endpoint.
 exact(decl_word_source RuleRec m primitiveDeclRead ruleFields ScanCursorRule.fields 7 (mkRuleRec 0 0 0) index
  (rule_source_fields m Size)(primitive_slot_progress ruleFields m)Size ltac:(lia)).
Qed.
End AguaLFrontSourceDeclPrimitiveValues.
Print Assumptions AguaLFrontSourceDeclPrimitiveValues.axiom_source_value.
Print Assumptions AguaLFrontSourceDeclPrimitiveValues.thm_source_value.
Print Assumptions AguaLFrontSourceDeclPrimitiveValues.opaque_source_value.
Print Assumptions AguaLFrontSourceDeclPrimitiveValues.ctor_source_value.
Print Assumptions AguaLFrontSourceDeclPrimitiveValues.type_source_value.
Print Assumptions AguaLFrontSourceDeclPrimitiveValues.rule_source_value.
