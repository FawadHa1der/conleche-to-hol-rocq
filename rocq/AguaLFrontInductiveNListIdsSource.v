(** Complete original constructor-list field reader: the returned source
    endpoint, published pointer/count and every physical ID are exact. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 ScanCursorResult ScanCursorNatList AguaLFrontNatListCode AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsNumber AguaLFrontInductiveNListCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveNListIdsExecution
 AguaLFrontInductiveNListIdsReadback.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 ScanCursorResult AguaLFrontNatListCode AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsNumber AguaLFrontInductiveNListCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveNListIdsExecution
 AguaLFrontInductiveNListIdsReadback.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNListIdsSource.
Theorem ind_nlist_ids_source p fuel name s kind base start offset returned final ids ending:
 lookup p name=Some exactIndNList->
 lookup p "scan_nat_list"=Some(exactNatList "num_end")->
 lookup p "ifl_ids"=Some(exactIndIds "ifl_alloc" "num_end" "read_nat" "ifl_push")->
 IndIdsLookups p "num_end" "skip_digits" "read_nat" "ifl_push" "ifl_alloc"->
 lookup p "fld_put"=Some exactIndFieldPut->U kind<>3->WorkReady(heap s)71->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[kind;base;start;W 5;offset]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\exists vector count,
 readWord(heap final)(indFieldArray kind)(add base offset)=vector/\
 readWord(heap final)(indFieldArray kind)(add base(add offset(W 1)))=count/\
 U vector=U(readWord(heap s)(tier0 71)(W 0))+1/\U count=Z.of_nat(List.length ids)/\
 WorkReady(heap final)71/\WorkSegment(heap final)71 vector(map(fun n=>W(Z.of_nat n))ids)/\
 WordStoreFrame[70;71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0))/\Forall(fun n=>Z.of_nat n<wordModulus)ids.
Proof.
 intros Lookup List Ids Callees Put Kind Ready Size Read Run.
 destruct(ind_nlist_ids_execution p fuel name s kind base start offset returned final ids ending
 Lookup List Ids Callees Put Ready Size Read Run)
 as[Returned[Locals[populated[vector[count[Heap[Base[Count[After[Segment[Frame[Prefix[Ranges[VectorBound CountBound]]]]]]]]]]]]]].
 pose proof(ind_nlist_ids_fields_frame populated kind base offset vector count Kind)as Fields.
 destruct(ind_nlist_ids_fields_segment populated kind base offset vector count _ Kind After Segment)as[FinalReady[FinalSegment _]].
 destruct(ind_nlist_ids_fields_readback populated kind base offset vector count VectorBound CountBound)as[VectorRead CountRead].
 split;[exact Returned|split;[exact Locals|exists vector,count;rewrite Heap]].
 split;[exact VectorRead|].
 split;[exact CountRead|].
 split;[exact Base|].
 split;[exact Count|].
 split;[exact FinalReady|].
 split;[exact FinalSegment|].
 split.
 - eapply word_store_trans.
   + apply(word_store_widen[71]%nat[70;71]%nat(heap s)populated);[intros a Member;cbn in Member|-*;intuition|exact Frame].
   + apply(word_store_widen[70]%nat[70;71]%nat populated _);[intros a Member;cbn in Member|-*;intuition|exact Fields].
 - split;[|exact Ranges].
   intros i Inside;unfold readWord;rewrite(ind_nlist_ids_fields_lists populated kind base offset vector count Kind).
   apply Prefix;exact Inside.
Qed.
End AguaLFrontInductiveNListIdsSource.
Print Assumptions AguaLFrontInductiveNListIdsSource.ind_nlist_ids_source.
