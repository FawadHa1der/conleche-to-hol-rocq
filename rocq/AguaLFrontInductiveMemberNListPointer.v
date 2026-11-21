(** Original parameter/drop-list member dispatch derives source-list pointers
    from the actual reader call, with no supplied call or fuel bound. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList ScanCursorResult ScanCursorNatList
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontSourceConstantPayload
 AguaLFrontInductiveNListCode AguaLFrontInductiveNListPointer AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth.
Import ListNotations X64Words AguaL AguaLFrontInputList ScanCursorResult
 AguaLFrontSkipCode AguaLFrontNumEndCode AguaLFrontNatListCode AguaLFrontSourceConstantPayload
 AguaLFrontInductiveNListCode AguaLFrontInductiveNListPointer AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberNListPointer.
Definition indPointerLeaf(keep:bool):=if keep then IndLeafParams else IndLeafDropList.
Theorem ind_member_nlist_pointer p fuel name s kind base position key start keep offset element returned final ids ending:
 lookup p name=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 indSlotValues kind key=[indLeafCode(indPointerLeaf keep);offset;element]->
 lookup p "ind_nlist"=Some exactIndNList->
 lookup p "scan_nat_list"=Some(exactNatList "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->lookup p "fld_put"=Some exactIndFieldPut->
 Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorNatList.scanNatList(frontInput(heap s))(Z.to_nat(U start))=Success ids ending->
 invoke p(exec p fuel)name[kind;base;position;key;start]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\
 heap final=indNListPointerMemory(heap s)kind base offset keep start/\ListPointer(heap final)start ids.
Proof.
 intros Code Dispatch Meaning List Scan Number Digits Put Size Parsed Run.
 destruct(ind_member_leaf_call p fuel name s kind base position key start(indPointerLeaf keep)offset element returned final
 Code Dispatch Meaning Run)as[remaining[values[Fuel[Call Returned]]]].
 destruct keep;cbn[indPointerLeaf indLeafName indLeafArgs indLeafCode]in Call|-*.
 all:destruct remaining as[|remaining];[exfalso;eapply invoke_one_call_rejected;[exact List|exact Call]|].
 - destruct(ind_nlist_pointer p remaining "ind_nlist" s kind base start offset values final true ids ending
   List Scan Number Digits Put Size Parsed Call)as[Values[Locals[Heap Pointer]]].
   rewrite Values in Returned;cbn[hd]in Returned;repeat split;assumption.
 - destruct(ind_nlist_pointer p remaining "ind_nlist" s kind base start offset values final false ids ending
   List Scan Number Digits Put Size Parsed Call)as[Values[Locals[Heap Pointer]]].
   rewrite Values in Returned;cbn[hd]in Returned;repeat split;assumption.
Qed.
End AguaLFrontInductiveMemberNListPointer.
Print Assumptions AguaLFrontInductiveMemberNListPointer.ind_member_nlist_pointer.
