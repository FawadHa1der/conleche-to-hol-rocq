(** Original type parameter/all members retain the exact source list
    pointer; only levelParams writes its cell, and all is physically dropped. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult ScanCursorNatList
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontSourceConstantPayload
 AguaLFrontInductiveMemberCode AguaLFrontInductiveSlotCode AguaLFrontInductiveNListCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberNListPointer AguaLFrontInductiveRecordOwnership.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInputList AguaLFrontKeyOracle ScanTypes ScanCursorResult
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontSourceConstantPayload
 AguaLFrontInductiveMemberCode AguaLFrontInductiveSlotCode AguaLFrontInductiveNListCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberNListPointer AguaLFrontInductiveRecordOwnership.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeListPointer.
Definition typePointerKey(keep:bool):=if keep then kLevelParams else kAll.
Definition typePointerOffset(keep:bool):=if keep then W 1 else W 0.
Theorem type_pointer_slot keep:
 indSlotValues(W 0)(W(Z.of_nat(keyCode(typePointerKey keep))))=[indLeafCode(indPointerLeaf keep);typePointerOffset keep;W 0].
Proof. destruct keep;vm_compute;reflexivity. Qed.
Local Opaque U W add.
Theorem ind_type_pointer_source p fuel s base position start keep ids ending returned final:
 lookup p "ind_member"=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 lookup p "ind_nlist"=Some exactIndNList->lookup p "scan_nat_list"=Some(exactNatList "num_end")->
 lookup p "num_end"=Some(exactNumEnd "skip_digits")->lookup p "skip_digits"=Some(exactSkip decimalClasses)->
 lookup p "fld_put"=Some exactIndFieldPut->RecordOwned(heap s)base(W 11)->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->(start<=List.length(frontInput(heap s)))%nat->
 ScanCursorNatList.scanNatList(frontInput(heap s))start=Success ids ending->
 invoke p(exec p fuel)"ind_member"[W 0;base;position;W(Z.of_nat(keyCode(typePointerKey keep)));W(Z.of_nat start)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\RecordPreserved(heap s)(heap final)base(W 11)/\
 ListPointer(heap final)(W(Z.of_nat start))ids/\
 (keep=true->readWord(heap final)(tier0 70)(add base(W 1))=W(Z.of_nat start))/\
 (forall other,U other<11->(keep=false\/W 1<>other)->
 readWord(heap final)(tier0 70)(add base other)=readWord(heap s)(tier0 70)(add base other)).
Proof.
 intros Member Slot NList Scan Number Digits Put Owned Size Bound Parsed Run.
 assert(Length:List.length(frontInput(heap s))=List.length(AguaL.bytes(heap s)243))by(unfold frontInput;apply length_map).
 assert(Source:ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U(W(Z.of_nat start))))=Success ids ending).
 { rewrite U_W,Z.mod_small by lia;rewrite Nat2Z.id;exact Parsed. }
 destruct(ind_member_nlist_pointer p fuel "ind_member" s(W 0)base position(W(Z.of_nat(keyCode(typePointerKey keep))))(W(Z.of_nat start))
 keep(typePointerOffset keep)(W 0)returned final ids ending Member Slot(type_pointer_slot keep)NList Scan Number Digits Put Size Source Run)
 as[Returned[Locals[Heap Pointer]]].
 split;[exact Returned|split;[exact Locals|]];destruct keep.
 - change(indNListPointerMemory(heap s)(W 0)base(typePointerOffset true)true(W(Z.of_nat start)))
   with(indFieldMemory(heap s)(W 0)base(W 1)(W(Z.of_nat start)))in Heap.
   destruct(record_field_preserved(heap s)(W 0)base(W 11)(W 1)(W(Z.of_nat start))
   ltac:(change(0<>3);discriminate)Owned ltac:(change(1<11);lia))as[Preserved[Stored Other]].
   split;[rewrite Heap;exact Preserved|split;[exact Pointer|split]].
   + intros _;rewrite Heap;exact Stored.
   + intros other BoundOther[Impossible|Different];[discriminate|rewrite Heap;apply Other;assumption].
 - change(indNListPointerMemory(heap s)(W 0)base(typePointerOffset false)false(W(Z.of_nat start)))with(heap s)in Heap.
   split;[rewrite Heap;apply record_preserved_refl;exact Owned|split;[exact Pointer|split;[discriminate|]]].
   intros;rewrite Heap;reflexivity.
Qed.
End AguaLFrontInductiveTypeListPointer.
Print Assumptions AguaLFrontInductiveTypeListPointer.ind_type_pointer_source.
