(** All real primitive declaration callees execute at an input-sized budget.
    The program premises identify exact emitted definitions, not outcomes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclFields AguaLFrontDeclIteration
 AguaLFrontDeclLoop AguaLFrontDeclPrimitive AguaLFrontSlotNatCode AguaLFrontSlotNatComplete AguaLFrontNumEndCode
 AguaLFrontSkipCode AguaLFrontBoolCode AguaLFrontBoolComplete AguaLFrontMatchCode
 AguaLFrontNatListCode AguaLFrontNatListInvocationComplete AguaLFrontKeyEndCode AguaLFrontValueAtCode
 AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode AguaLFrontMemberInvocationComplete.
Import ListNotations X64Words AguaL AguaLFrontDeclCode AguaLFrontDeclRead AguaLFrontDeclFields AguaLFrontDeclIteration
 AguaLFrontDeclLoop AguaLFrontDeclPrimitive AguaLFrontSlotNatCode AguaLFrontSlotNatComplete AguaLFrontNumEndCode
 AguaLFrontSkipCode AguaLFrontBoolCode AguaLFrontBoolComplete AguaLFrontMatchCode
 AguaLFrontNatListCode AguaLFrontNatListInvocationComplete AguaLFrontKeyEndCode AguaLFrontValueAtCode
 AguaLFrontKeyDispatchCode AguaLFrontKeyGroups AguaLFrontMemberCode AguaLFrontMemberInvocationComplete.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclPrimitiveCalls.
Record PrimitiveDeclProgram p:Prop:={
 primitive_slot:lookup p "slot_nat"=Some(exactSlotNat "num_end");
 primitive_number:lookup p "num_end"=Some(exactNumEnd "skip_digits");
 primitive_digits:lookup p "skip_digits"=Some(exactSkip decimalClasses);
 primitive_bool:lookup p "scan_bool"=Some(exactBool "match_lit");
 primitive_match:lookup p "match_lit"=Some(exactMatch boolLiteralBytes);
 primitive_list:lookup p "scan_nat_list"=Some(exactNatList "num_end");
 primitive_member:lookup p "next_member"=Some(exactNextMember "key_end" "value_at" "key_at");
 primitive_key:lookup p "key_end"=Some exactKeyEnd;
 primitive_value:lookup p "value_at"=Some(exactValueAt "skip_ws");
 primitive_space:lookup p "skip_ws"=Some(exactSkip whitespaceClasses);
 primitive_classify:lookup p "key_at"=Some frontKeyAt;
 primitive_groups:groupsReady p frontKeyGroups}.
Definition declPrimitiveBudget m:=(7+List.length(bytes m 243))%nat.
Theorem primitive_decl_reads p fields fuel s:
 PrimitiveDeclProgram p->PrimitiveFields fields->
 Z.of_nat(List.length(bytes(heap s)243))<wordModulus->
 (declPrimitiveBudget(heap s)<=fuel)%nat->DeclReads p(exec p fuel)fields primitiveDeclRead s.
Proof.
 intros Ready Fields Size Enough f Member;destruct(Fields f Member)as[Reader|[Reader|Reader]];rewrite Reader;
 cbn[declReaderName declReadInputs].
 - cbn[primitiveDeclRead declReadValues readEnd];destruct fuel as[|[|[|fuel]]];try(unfold declPrimitiveBudget in Enough;lia).
   apply(slot_nat_complete p fuel "slot_nat" "num_end" "skip_digits");apply Ready.
 - rewrite primitive_bool_values;apply(bool_complete p fuel "scan_bool" "match_lit");try apply Ready;
   unfold declPrimitiveBudget in Enough;lia.
 - rewrite primitive_list_values by exact Size;
   apply(nat_list_complete p fuel "scan_nat_list" "num_end" "skip_digits");try apply Ready;try exact Size;
   unfold declPrimitiveBudget in Enough;lia.
Qed.
Theorem primitive_decl_calls p fields m:
 PrimitiveDeclProgram p->PrimitiveFields fields->Z.of_nat(List.length(bytes m 243))<wordModulus->
 DeclCalls p "next_member" fields primitiveDeclRead m(declPrimitiveBudget m).
Proof.
 intros Ready Fields Size fuel s Enough Heap;split.
 - rewrite <-Heap;apply(next_member_complete p fuel "next_member" "key_end" "value_at" "skip_ws" "key_at");
   try apply Ready;rewrite Heap;[exact Size|unfold declPrimitiveBudget in Enough;lia].
 - apply primitive_decl_reads;try assumption;rewrite decl_member_heap,Heap;assumption.
Qed.
End AguaLFrontDeclPrimitiveCalls.
Print Assumptions AguaLFrontDeclPrimitiveCalls.primitive_decl_calls.
