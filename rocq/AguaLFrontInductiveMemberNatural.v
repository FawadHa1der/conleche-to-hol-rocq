(** Successful original numeric member dispatch derives source values and
    actual field writes, including optional-presence flags and word bounds. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSlotNatCode AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatCode AguaLFrontInductiveNumCode AguaLFrontInductiveNumSource AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth
 ScanCursorResult ScanCursorObjectReaders.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSlotNatCode AguaLFrontSkipCode AguaLFrontNumEndCode
 AguaLFrontReadNatCode AguaLFrontInductiveNumCode AguaLFrontInductiveNumSource AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberNatural.
Theorem ind_member_natural_source p fuel name s kind base position key index leaf offset element returned final value ending:
 (leaf=IndLeafNatural\/leaf=IndLeafOptional)->
 lookup p name=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 indSlotValues kind key=[indLeafCode leaf;offset;element]->lookup p "ind_num"=Some exactIndNum->
 lookup p "slot_nat"=Some(exactSlotNat "num_end")->lookup p "num_end"=Some(exactNumEnd "skip_digits")->
 lookup p "skip_digits"=Some(exactSkip decimalClasses)->lookup p "read_nat"=Some exactReadNat->
 lookup p "fld_put"=Some exactIndFieldPut->Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 (position<index<=List.length(frontInput(heap s)))%nat->
 ScanCursorObjectReaders.natural(frontInput(heap s))index=Success value ending->
 invoke p(exec p fuel)name[kind;base;W(Z.of_nat position);key;W(Z.of_nat index)]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\Z.of_nat value<wordModulus/\
 heap final=indNumMemory(heap s)kind base(indLeafCode leaf)offset(W(Z.of_nat value)).
Proof.
 intros Cases Code Dispatch Meaning Num Slot Number Digits Read Put Size Bounds Parsed Run.
 destruct(ind_member_leaf_call p fuel name s kind base(W(Z.of_nat position))key(W(Z.of_nat index))leaf offset element returned final
 Code Dispatch Meaning Run)as[remaining[values[Fuel[Call Returned]]]].
 destruct Cases as[->| ->];cbn[indLeafName indLeafArgs indLeafCode]in Call|-*.
 all:destruct remaining as[|remaining];[exfalso;eapply invoke_one_call_rejected;[exact Num|exact Call]|].
 all:destruct(ind_num_source p remaining "ind_num" s kind base position index _ offset values final value ending
 Num Slot Number Digits Read Put Size Bounds Parsed Call)as[Values[Locals[Range Heap]]].
 all:rewrite Values in Returned;cbn[hd]in Returned;repeat split;assumption.
Qed.
End AguaLFrontInductiveMemberNatural.
Print Assumptions AguaLFrontInductiveMemberNatural.ind_member_natural_source.
