(** Successful numeric member dispatch derives the original scanner calls
    and exact scalar/optional field writes, with no supplied payload or fuel. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSlotNatCode AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatCode AguaLFrontInductiveNumCode AguaLFrontInductiveNumExecution AguaLFrontInductiveFieldPutCode
 AguaLFrontSlotNatExecution AguaLFrontReadNatValue AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth
 ScanCursorResult ScanCursorObjectReaders.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSlotNatCode AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatCode AguaLFrontInductiveNumCode AguaLFrontInductiveNumExecution AguaLFrontInductiveFieldPutCode
 AguaLFrontSlotNatExecution AguaLFrontReadNatValue AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberNumericExecution.
Local Opaque U W slotNatValue readNatValue.
Theorem ind_member_numeric_execution p fuel name s kind base position key start leaf offset element returned final:
 (leaf=IndLeafNatural\/leaf=IndLeafOptional)->
 lookup p name=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 indSlotValues kind key=[indLeafCode leaf;offset;element]->lookup p "ind_num"=Some exactIndNum->
 lookup p "slot_nat"=Some(exactSlotNat "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->lookup p "read_nat"=Some exactReadNat->
 lookup p "fld_put"=Some exactIndFieldPut->
 invoke p(exec p fuel)name[kind;base;position;key;start]s=Ok(returned,final)->
 returned=[slotNatValue(heap s)position start]/\locals final=locals s/\
 readNatValue(heap s)start(slotNatValue(heap s)position start)<>W 18446744073709551615/\
 heap final=indNumMemory(heap s)kind base(indLeafCode leaf)offset(readNatValue(heap s)start(slotNatValue(heap s)position start)).
Proof.
 intros Cases Code Dispatch Meaning Num Slot Number Digits Read Put Run.
 destruct(ind_member_leaf_call p fuel name s kind base position key start leaf offset element returned final
 Code Dispatch Meaning Run)as[remaining[values[Fuel[Call Returned]]]].
 destruct Cases as[->| ->];cbn[indLeafName indLeafArgs indLeafCode]in Call|-*.
 all:destruct remaining as[|remaining];[exfalso;eapply invoke_one_call_rejected;[exact Num|exact Call]|].
 all:destruct(ind_num_execution p remaining "ind_num" s kind base position start _ offset values final
 Num Slot Number Digits Read Put Call)as[Values[Locals[Sentinel Heap]]].
 all:rewrite Values in Returned;cbn[hd]in Returned;repeat split;assumption.
Qed.
End AguaLFrontInductiveMemberNumericExecution.
Print Assumptions AguaLFrontInductiveMemberNumericExecution.ind_member_numeric_execution.
