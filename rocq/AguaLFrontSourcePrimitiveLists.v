(** Real rule, constructor and inductive-type list validator values match
    the direct source scanners with their actual child parsers. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontDeclSchemas AguaLFrontRuleSchema
 AguaLFrontDeclPrimitive AguaLFrontDeclUniform AguaLFrontObjectListInvocation
 AguaLFrontSourceObjectListState AguaLFrontSourceObjectListValue AguaLFrontSourceDeclPrimitiveValues
 AguaLFrontSourceContainerEndpoints AguaLFrontSourceSubEnd ScanTypes ScanCursor ScanCursorResult ScanCursorList
 ScanCursorRule ScanCursorIndCtor ScanCursorIndType ScanCursorRuleList ScanCursorIndCtorList ScanCursorIndTypeList.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontDeclSchemas AguaLFrontRuleSchema
 AguaLFrontDeclPrimitive AguaLFrontDeclUniform AguaLFrontObjectListInvocation
 AguaLFrontSourceObjectListState AguaLFrontSourceObjectListValue AguaLFrontSourceDeclPrimitiveValues
 AguaLFrontSourceContainerEndpoints AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourcePrimitiveLists.
Local Opaque word byte U W declWordValue objectListValue.
Definition ruleListValue:=objectListValue(declWordValue primitiveDeclRead ruleFields 7).
Theorem rule_reader_source m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ObjectReaderSource RuleRec m(declWordValue primitiveDeclRead ruleFields 7)ScanCursorRule.scanRule.
Proof.
 intros Size i Bound;assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split.
 - rewrite rule_source_value by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity.
 - rewrite ScanCursorRule.generic,mapped_endpoint;apply object_endpoint_bound.
Qed.
Theorem rule_list_generic b i:ScanCursorRuleList.scanRules b i=
 ScanCursorList.scanList(Nat.eqb 123)ScanCursorRule.scanRule b i.
Proof.
 unfold ScanCursorRuleList.scanRules,ScanCursorRuleList.scanRuleListLoop,ScanCursorList.scanList,ScanCursorList.scanListLoop.
 destruct(Nat.eqb(ScanCursor.byteAt b i)91);[apply ScanCursorRuleList.loop_spec|reflexivity].
Qed.
Theorem rule_list_source m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ruleListValue m index=W(Z.of_nat(readerEnd(ScanCursorRuleList.scanRules(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;unfold ruleListValue;rewrite rule_list_generic;
 exact(object_list_value_source RuleRec m(declWordValue primitiveDeclRead ruleFields 7)ScanCursorRule.scanRule index Size(rule_reader_source m Size)).
Qed.
Definition ctorListValue:=objectListValue(declWordValue primitiveDeclRead indCtorFields 252).
Theorem ctor_reader_source m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ObjectReaderSource IndCtorRec m(declWordValue primitiveDeclRead indCtorFields 252)ScanCursorIndCtor.scanIndCtor.
Proof.
 intros Size i Bound;assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split.
 - rewrite ctor_source_value by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity.
 - rewrite ScanCursorIndCtor.generic,mapped_endpoint;apply object_endpoint_bound.
Qed.
Theorem ctor_list_generic b i:ScanCursorIndCtorList.scanIndCtors b i=
 ScanCursorList.scanList(Nat.eqb 123)ScanCursorIndCtor.scanIndCtor b i.
Proof.
 unfold ScanCursorIndCtorList.scanIndCtors,ScanCursorIndCtorList.scanIndCtorListLoop,ScanCursorList.scanList,ScanCursorList.scanListLoop.
 destruct(Nat.eqb(ScanCursor.byteAt b i)91);[apply ScanCursorIndCtorList.loop_spec|reflexivity].
Qed.
Theorem ctor_list_source m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ctorListValue m index=W(Z.of_nat(readerEnd(ScanCursorIndCtorList.scanIndCtors(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;unfold ctorListValue;rewrite ctor_list_generic;
 exact(object_list_value_source IndCtorRec m(declWordValue primitiveDeclRead indCtorFields 252)ScanCursorIndCtor.scanIndCtor index Size(ctor_reader_source m Size)).
Qed.
Definition typeListValue:=objectListValue(declWordValue primitiveDeclRead indTypeFields 2046).
Theorem type_reader_source m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ObjectReaderSource IndTypeRec m(declWordValue primitiveDeclRead indTypeFields 2046)ScanCursorIndType.scanIndType.
Proof.
 intros Size i Bound;assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split.
 - rewrite type_source_value by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity.
 - rewrite ScanCursorIndType.generic,mapped_endpoint;apply object_endpoint_bound.
Qed.
Theorem type_list_generic b i:ScanCursorIndTypeList.scanIndTypes b i=
 ScanCursorList.scanList(Nat.eqb 123)ScanCursorIndType.scanIndType b i.
Proof.
 unfold ScanCursorIndTypeList.scanIndTypes,ScanCursorIndTypeList.scanIndTypeListLoop,ScanCursorList.scanList,ScanCursorList.scanListLoop.
 destruct(Nat.eqb(ScanCursor.byteAt b i)91);[apply ScanCursorIndTypeList.loop_spec|reflexivity].
Qed.
Theorem type_list_source m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 typeListValue m index=W(Z.of_nat(readerEnd(ScanCursorIndTypeList.scanIndTypes(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;unfold typeListValue;rewrite type_list_generic;
 exact(object_list_value_source IndTypeRec m(declWordValue primitiveDeclRead indTypeFields 2046)ScanCursorIndType.scanIndType index Size(type_reader_source m Size)).
Qed.
Theorem rule_list_reader_source m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ObjectReaderSource(list RuleRec)m ruleListValue ScanCursorRuleList.scanRules.
Proof.
 intros Size i Bound;assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split;[rewrite rule_list_source by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity|].
 rewrite rule_list_generic;apply list_endpoint_bound.
Qed.
Theorem ctor_list_reader_source m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ObjectReaderSource(list IndCtorRec)m ctorListValue ScanCursorIndCtorList.scanIndCtors.
Proof.
 intros Size i Bound;assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split;[rewrite ctor_list_source by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity|].
 rewrite ctor_list_generic;apply list_endpoint_bound.
Qed.
Theorem type_list_reader_source m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ObjectReaderSource(list IndTypeRec)m typeListValue ScanCursorIndTypeList.scanIndTypes.
Proof.
 intros Size i Bound;assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split;[rewrite type_list_source by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity|].
 rewrite type_list_generic;apply list_endpoint_bound.
Qed.
End AguaLFrontSourcePrimitiveLists.
Print Assumptions AguaLFrontSourcePrimitiveLists.rule_list_source.
Print Assumptions AguaLFrontSourcePrimitiveLists.ctor_list_source.
Print Assumptions AguaLFrontSourcePrimitiveLists.type_list_source.
