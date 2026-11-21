(** Both optional constructor members derive their source natural, set the
    real presence flag and publish the exact value without touching neighbors. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult ScanCursorObjectReaders
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberNatural AguaLFrontInductiveNumCode
 AguaLFrontInductiveRuleLookups AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecordPair
 AguaLFrontInductiveRecordPairOther AguaLFrontInductiveRecordPairRead AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveCtorSourceSlots.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle ScanCursorResult
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberNatural AguaLFrontInductiveNumCode
 AguaLFrontInductiveRuleLookups AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecordPair
 AguaLFrontInductiveRecordPairOther AguaLFrontInductiveRecordPairRead AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveCtorSourceSlots.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorOptional.
Local Opaque U W add.
Theorem ind_ctor_optional_source p fuel s base position key start index value ending returned final:
 IndRuleLookups p->RecordOwned(heap s)base(W 10)->ctorOptionalIndex key=Some index->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 (position<start<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))start=Success value ending->
 invoke p(exec p fuel)"ind_member"[W 1;base;W(Z.of_nat position);W(Z.of_nat(keyCode key));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\Z.of_nat value<wordModulus/\
 RecordPreserved(heap s)(heap final)base(W 10)/\
 readWord(heap final)(tier0 70)(add base(W(Z.of_nat(ctorOptionalOffset index))))=W 1/\
 readWord(heap final)(tier0 70)(add base(add(W(Z.of_nat(ctorOptionalOffset index)))(W 1)))=W(Z.of_nat value)/\
 (forall other,U other<10->W(Z.of_nat(ctorOptionalOffset index))<>other->add(W(Z.of_nat(ctorOptionalOffset index)))(W 1)<>other->
 readWord(heap final)(tier0 70)(add base other)=readWord(heap s)(tier0 70)(add base other)).
Proof.
 intros[Member Slot Numeric SlotNatural Number Digits Read Put]Owned Key Size Bounds Parsed Run.
 destruct(ctor_optional_dispatch key index Key)as[Index Meaning].
 destruct(ind_member_natural_source p fuel "ind_member" s(W 1)base position(W(Z.of_nat(keyCode key)))start
 IndLeafOptional(W(Z.of_nat(ctorOptionalOffset index)))(W 0)returned final value ending(or_intror eq_refl)
 Member Slot Meaning Numeric SlotNatural Number Digits Read Put Size Bounds Parsed Run)
 as[Returned[Locals[Range Heap]]].
 change(indNumMemory(heap s)(W 1)base(indLeafCode IndLeafOptional)(W(Z.of_nat(ctorOptionalOffset index)))(W(Z.of_nat value)))
 with(indNListIdsMemory(heap s)(W 1)base(W(Z.of_nat(ctorOptionalOffset index)))(W 1)(W(Z.of_nat value)))in Heap.
 assert(Fits:U(W(Z.of_nat(ctorOptionalOffset index)))+2<=U(W 10)).
 { destruct index as[|[|index]];[change(6+2<=10);lia|change(8+2<=10);lia|lia]. }
 assert(Kind:U(W 1)<>3)by(change(1<>3);lia).
 pose proof(record_pair_preserved(heap s)(W 1)base(W 10)(W(Z.of_nat(ctorOptionalOffset index)))(W 1)(W(Z.of_nat value))Kind Owned Fits)as Preserved.
 destruct(record_pair_read(heap s)(W 1)base(W 10)(W(Z.of_nat(ctorOptionalOffset index)))(W 1)(W(Z.of_nat value))Kind Owned Fits)as[Flag Stored].
 split;[exact Returned|split;[exact Locals|split;[exact Range|]]];rewrite Heap.
 split;[exact Preserved|split;[exact Flag|split;[exact Stored|]]].
 intros other Bound First Second;apply record_pair_other with(size:=W 10);assumption.
Qed.
End AguaLFrontInductiveCtorOptional.
Print Assumptions AguaLFrontInductiveCtorOptional.ind_ctor_optional_source.
