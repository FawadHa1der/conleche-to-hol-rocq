(** Every actual constructor natural member stores the strict source natural
    in its designated cell, preserving all other fields and owned records. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult ScanCursorObjectReaders
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberNatural AguaLFrontInductiveNumCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveRuleLookups AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorSourceSlots.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberNatural AguaLFrontInductiveNumCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveRuleLookups AguaLFrontInductiveRecordOwnership AguaLFrontInductiveCtorSourceSlots.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorNatural.
Local Opaque U W add.
Theorem ind_ctor_natural_source p fuel s base position key start index value ending returned final:
 IndRuleLookups p->RecordOwned(heap s)base(W 10)->ctorNaturalIndex key=Some index->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 (position<start<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))start=Success value ending->
 invoke p(exec p fuel)"ind_member"[W 1;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\Z.of_nat value<wordModulus/\
 RecordPreserved(heap s)(heap final)base(W 10)/\
 readWord(heap final)(tier0 70)(add base(W(Z.of_nat(ctorNaturalOffset index))))=W(Z.of_nat value)/\
 (forall other,U other<10->W(Z.of_nat(ctorNaturalOffset index))<>other->
 readWord(heap final)(tier0 70)(add base other)=readWord(heap s)(tier0 70)(add base other)).
Proof.
 intros[Member Slot Numeric SlotNatural Number Digits Read Put]Owned Key Size Bounds Parsed Run.
 destruct(ctor_natural_dispatch key index Key)as[Index[Offset Meaning]].
 destruct(ind_member_natural_source p fuel "ind_member" s(W 1)base position(W(Z.of_nat(keyCode key)))start
 IndLeafNatural(W(Z.of_nat(ctorNaturalOffset index)))(W 0)returned final value ending(or_introl eq_refl)
 Member Slot Meaning Numeric SlotNatural Number Digits Read Put Size Bounds Parsed Run)
 as[Returned[Locals[Range Heap]]].
 change(indNumMemory(heap s)(W 1)base(indLeafCode IndLeafNatural)(W(Z.of_nat(ctorNaturalOffset index)))(W(Z.of_nat value)))
 with(indFieldMemory(heap s)(W 1)base(W(Z.of_nat(ctorNaturalOffset index)))(W(Z.of_nat value)))in Heap.
 assert(WordOffset:U(W(Z.of_nat(ctorNaturalOffset index)))<U(W 10)).
 { rewrite U_W,Z.mod_small by(unfold wordModulus;lia);change(U(W 10))with 10;lia. }
 destruct(record_field_preserved(heap s)(W 1)base(W 10)(W(Z.of_nat(ctorNaturalOffset index)))(W(Z.of_nat value))
 ltac:(change(1<>3);discriminate)Owned WordOffset)as[Preserved[Stored Other]].
 split;[exact Returned|split;[exact Locals|split;[exact Range|]]].
 rewrite Heap;split;[exact Preserved|split;[exact Stored|exact Other]].
Qed.
End AguaLFrontInductiveCtorNatural.
Print Assumptions AguaLFrontInductiveCtorNatural.ind_ctor_natural_source.
