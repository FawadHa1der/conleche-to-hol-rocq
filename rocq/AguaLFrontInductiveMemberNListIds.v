(** Original member routing to the constructor-ID reader derives the exact
    source endpoint and physical vector, including record/list separation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 ScanCursorResult ScanCursorNatList AguaLFrontNatListCode AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsNumber AguaLFrontInductiveNListCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveNListIdsExecution
 AguaLFrontInductiveNListIdsReadback AguaLFrontInductiveNListIdsSource
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf
 AguaLFrontInductiveMemberDepth AguaLFrontInductiveMemberIdsKind.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInputList
 ScanCursorResult AguaLFrontNatListCode AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkSegment
 AguaLFrontInductiveIdsCode AguaLFrontInductiveIdsNumber AguaLFrontInductiveNListCode AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveFieldStoreFrame AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveNListIdsExecution
 AguaLFrontInductiveNListIdsReadback AguaLFrontInductiveNListIdsSource
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf
 AguaLFrontInductiveMemberDepth AguaLFrontInductiveMemberIdsKind.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberNListIds.
Theorem ind_member_nlist_ids_source p fuel name s kind base position key start offset element returned final ids ending:
 lookup p name=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 indSlotValues kind key=[W 5;offset;element]->lookup p "ind_nlist"=Some exactIndNList->
 lookup p "scan_nat_list"=Some(exactNatList "num_end")->
 lookup p "ifl_ids"=Some(exactIndIds "ifl_alloc" "num_end" "read_nat" "ifl_push")->
 IndIdsLookups p "num_end" "skip_digits" "read_nat" "ifl_push" "ifl_alloc"->
 lookup p "fld_put"=Some exactIndFieldPut->WorkReady(heap s)71->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke p(exec p fuel)name[kind;base;position;key;start]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\exists vector count,
 readWord(heap final)(indFieldArray kind)(add base offset)=vector/\
 readWord(heap final)(indFieldArray kind)(add base(add offset(W 1)))=count/\
 U vector=U(readWord(heap s)(tier0 71)(W 0))+1/\U count=Z.of_nat(List.length ids)/\
 WorkReady(heap final)71/\WorkSegment(heap final)71 vector(map(fun n=>W(Z.of_nat n))ids)/\
 WordStoreFrame[70;71]%nat(heap s)(heap final)/\
 WorkPrefix(heap s)(heap final)71(readWord(heap s)(tier0 71)(W 0))/\Forall(fun n=>Z.of_nat n<wordModulus)ids.
Proof.
 intros Code Dispatch Meaning List Scan Ids Callees Put Ready Size Read Run.
 destruct(ind_member_leaf_call p fuel name s kind base position key start IndLeafIds offset element returned final
 Code Dispatch Meaning Run)as[remaining[values[Fuel[Call Returned]]]].
 cbn[indLeafName indLeafArgs indLeafCode]in Call.
 destruct remaining as[|remaining];[exfalso;eapply invoke_one_call_rejected;[exact List|exact Call]|].
 destruct(ind_nlist_ids_source p remaining "ind_nlist" s kind base start offset values final ids ending
 List Scan Ids Callees Put(ind_slot_ids_nonrule kind key offset element Meaning)Ready Size Read Call)
 as[Values[Locals Physical]].
 rewrite Values in Returned;cbn[hd]in Returned;split;[exact Returned|split;assumption].
Qed.
End AguaLFrontInductiveMemberNListIds.
Print Assumptions AguaLFrontInductiveMemberNListIds.ind_member_nlist_ids_source.
