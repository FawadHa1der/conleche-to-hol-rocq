(** Original Boolean member dispatch derives the actual payload and exact
    store/drop behavior with no supplied reader call or fuel bound. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontBoolCode AguaLFrontMatchCode
 AguaLFrontInductiveBoolCode AguaLFrontInductiveBoolSource AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth ScanCursorResult.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontBoolCode AguaLFrontMatchCode
 AguaLFrontInductiveBoolCode AguaLFrontInductiveBoolSource AguaLFrontInductiveFieldPutCode
 AguaLFrontInductiveSlotCode AguaLFrontInductiveMemberCode AguaLFrontInductiveMemberLeaf AguaLFrontInductiveMemberDepth ScanCursorResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveMemberBool.
Theorem ind_member_bool_source p fuel name s kind base position key start leaf offset element returned final flag ending:
 (leaf=IndLeafBool\/leaf=IndLeafDropBool)->
 lookup p name=Some exactIndMember->lookup p "ind_slot"=Some exactIndSlot->
 indSlotValues kind key=[indLeafCode leaf;offset;element]->lookup p "ind_bool"=Some exactIndBool->
 lookup p "scan_bool"=Some(exactBool "match_lit")->lookup p "match_lit"=Some(exactMatch boolLiteralBytes)->
 lookup p "fld_put"=Some exactIndFieldPut->Z.of_nat(List.length(AguaL.bytes(heap s)243))<wordModulus->
 ScanCursorResult.scanBool(frontInput(heap s))(Z.to_nat(U start))=Success flag ending->
 invoke p(exec p fuel)name[kind;base;position;key;start]s=Ok(returned,final)->
 returned=[W(Z.of_nat ending)]/\locals final=locals s/\
 heap final=indBoolMemory(heap s)kind base(indLeafCode leaf)offset flag.
Proof.
 intros Cases Code Dispatch Meaning Bool Scan Match Put Size Parsed Run.
 destruct(ind_member_leaf_call p fuel name s kind base position key start leaf offset element returned final
 Code Dispatch Meaning Run)as[remaining[values[Fuel[Call Returned]]]].
 destruct Cases as[->| ->];cbn[indLeafName indLeafArgs indLeafCode]in Call|-*.
 all:destruct remaining as[|remaining];[exfalso;eapply invoke_one_call_rejected;[exact Bool|exact Call]|].
 all:destruct(ind_bool_source p remaining "ind_bool" s kind base start _ offset values final flag ending
 Bool Scan Match Put Size Parsed Call)as[Values[Locals Heap]].
 all:rewrite Values in Returned;cbn[hd]in Returned;repeat split;assumption.
Qed.
End AguaLFrontInductiveMemberBool.
Print Assumptions AguaLFrontInductiveMemberBool.ind_member_bool_source.
