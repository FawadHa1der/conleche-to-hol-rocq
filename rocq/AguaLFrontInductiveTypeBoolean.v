(** The actual type recursion/reflexivity/unsafe members store the strict source Boolean,
    preserve every other field, and retain the owned enclosing record. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult
 AguaLFrontBoolCode AguaLFrontMatchCode AguaLFrontInductiveMemberCode AguaLFrontInductiveSlotCode
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberBool AguaLFrontInductiveBoolCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeSourceSlots.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult
 AguaLFrontBoolCode AguaLFrontMatchCode AguaLFrontInductiveMemberCode AguaLFrontInductiveSlotCode
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberBool AguaLFrontInductiveBoolCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveTypeSourceSlots.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeBoolean.
Local Opaque U W add.
Theorem ind_type_boolean_source p fuel s base position key start index flag ending returned final:
 lookup p "ind_member"=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 lookup p "ind_bool"=Some exactIndBool->lookup p "scan_bool"=Some(exactBool "match_lit")->
 lookup p "match_lit"=Some(exactMatch boolLiteralBytes)->lookup p "fld_put"=Some exactIndFieldPut->
 RecordOwned(heap s)base(W 11)->typeBooleanIndex key=Some index->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(start<=List.length(frontInput(heap s)))%nat->
 ScanCursorResult.scanBool(frontInput(heap s))start=Success flag ending->
 invoke p(exec p fuel)"ind_member"[W 0;base;position;W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecordPreserved(heap s)(heap final)base(W 11)/\
 readWord(heap final)(tier0 70)(add base(W(Z.of_nat(typeBooleanOffset index))))=(if flag then W 1 else W 0)/\
 (forall other,U other<11->W(Z.of_nat(typeBooleanOffset index))<>other->
 readWord(heap final)(tier0 70)(add base other)=readWord(heap s)(tier0 70)(add base other)).
Proof.
 intros Member Slot Bool Scan Match Put Owned Key Size Bound Parsed Run.
 destruct(type_boolean_dispatch key index Key)as[Index[Offset Meaning]].
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 assert(Source:ScanCursorResult.scanBool(frontInput(heap s))(Z.to_nat(U(W(Z.of_nat start))))=Success flag ending).
 { rewrite U_W,Z.mod_small by lia;rewrite Nat2Z.id;exact Parsed. }
 destruct(ind_member_bool_source p fuel "ind_member" s(W 0)base position(W(Z.of_nat(keyCode key)))(W(Z.of_nat start))
 IndLeafBool(W(Z.of_nat(typeBooleanOffset index)))(W 0)returned final flag ending(or_introl eq_refl)
 Member Slot Meaning Bool Scan Match Put Size Source Run)as[Returned[Locals Heap]].
 change(indBoolMemory(heap s)(W 0)base(indLeafCode IndLeafBool)(W(Z.of_nat(typeBooleanOffset index)))flag)
 with(indFieldMemory(heap s)(W 0)base(W(Z.of_nat(typeBooleanOffset index)))(if flag then W 1 else W 0))in Heap.
 assert(WordOffset:U(W(Z.of_nat(typeBooleanOffset index)))<U(W 11)).
 { rewrite U_W,Z.mod_small by(unfold wordModulus;lia);change(U(W 11))with 11;lia. }
 destruct(record_field_preserved(heap s)(W 0)base(W 11)(W(Z.of_nat(typeBooleanOffset index)))(if flag then W 1 else W 0)
 ltac:(change(0<>3);discriminate)Owned WordOffset)as[Preserved[Stored Other]].
 split;[exact Returned|split;[exact Locals|]];rewrite Heap;split;[exact Preserved|split;[exact Stored|exact Other]].
Qed.
End AguaLFrontInductiveTypeBoolean.
Print Assumptions AguaLFrontInductiveTypeBoolean.ind_type_boolean_source.
