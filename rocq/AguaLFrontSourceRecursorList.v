(** The actual recursor-list validator is composed with the proved complete
    source recursor parser, including each recursor's nested rules. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontObjectListInvocation
 AguaLFrontSourceObjectListState AguaLFrontSourceObjectListValue AguaLFrontSourceRecursor AguaLFrontSourceDeclPrimitiveValues
 AguaLFrontSourceContainerEndpoints AguaLFrontSourceSubEnd ScanTypes ScanCursor ScanCursorResult ScanCursorList ScanCursorIndRec ScanCursorIndRecList.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputList AguaLFrontObjectListInvocation
 AguaLFrontSourceObjectListState AguaLFrontSourceObjectListValue AguaLFrontSourceRecursor AguaLFrontSourceDeclPrimitiveValues
 AguaLFrontSourceContainerEndpoints AguaLFrontSourceSubEnd ScanTypes ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceRecursorList.
Definition recListValue:=objectListValue recValue.
Local Opaque word byte U W objectListValue recValue.
Theorem rec_reader_source m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ObjectReaderSource IndRecRec m recValue ScanCursorIndRec.scanIndRec.
Proof.
 intros Size i Bound;assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split;[rewrite rec_source_value by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity|].
 rewrite ScanCursorIndRec.generic,mapped_endpoint;apply object_endpoint_bound.
Qed.
Theorem rec_list_generic b i:ScanCursorIndRecList.scanIndRecs b i=
 ScanCursorList.scanList(Nat.eqb 123)ScanCursorIndRec.scanIndRec b i.
Proof.
 unfold ScanCursorIndRecList.scanIndRecs,ScanCursorIndRecList.scanIndRecListLoop,ScanCursorList.scanList,ScanCursorList.scanListLoop.
 destruct(Nat.eqb(ScanCursor.byteAt b i)91);[apply ScanCursorIndRecList.loop_spec|reflexivity].
Qed.
Theorem rec_list_source m index:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 recListValue m index=W(Z.of_nat(readerEnd(ScanCursorIndRecList.scanIndRecs(frontInput m)(Z.to_nat(U index))))).
Proof.
 intro Size;unfold recListValue;rewrite rec_list_generic;
 exact(object_list_value_source IndRecRec m recValue ScanCursorIndRec.scanIndRec index Size(rec_reader_source m Size)).
Qed.
Theorem rec_list_reader_source m:Z.of_nat(List.length(AguaL.bytes m 243))<wordModulus->
 ObjectReaderSource(list IndRecRec)m recListValue ScanCursorIndRecList.scanIndRecs.
Proof.
 intros Size i Bound;assert(Length:List.length(frontInput m)=List.length(AguaL.bytes m 243))by(unfold frontInput;apply length_map).
 split;[rewrite rec_list_source by exact Size;rewrite word_constant_value by lia;rewrite Nat2Z.id;reflexivity|].
 rewrite rec_list_generic;apply list_endpoint_bound.
Qed.
End AguaLFrontSourceRecursorList.
Print Assumptions AguaLFrontSourceRecursorList.rec_list_source.
