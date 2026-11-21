(** A rule-field update stores its exact value while retaining the real
    allocated block, its header, other fields and all older/later objects. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveWorkBlockWrite
 AguaLFrontInductiveFieldPutCode.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveWorkBlockWrite
 AguaLFrontInductiveFieldPutCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleWrite.
Local Opaque U W add.
Theorem ind_rule_write m base offset value:
 WorkReady m 71->WorkBlock m 71 base(W 3)->U offset<3->
 let final:=indFieldMemory m(W 3)base offset value in
 WorkReady final 71/\WorkBlock final 71 base(W 3)/\
 readWord final(tier0 71)(W 0)=readWord m(tier0 71)(W 0)/\
 readWord final(tier0 71)(add base offset)=value/\WordStoreFrame[71]%nat m final/\
 (forall other,U other<3->offset<>other->readWord final(tier0 71)(add base other)=readWord m(tier0 71)(add base other))/\
 (forall index,U index<U base\/U base+3<=U index->readWord final(tier0 71)index=readWord m(tier0 71)index).
Proof.
 intros Ready Block Offset final;unfold final,indFieldMemory;change(indFieldArray(W 3))with(tier0 71).
 change(3)with(U(W 3))in Offset.
 destruct(work_block_field_write m 71 base(W 3)offset value Ready Block Offset)as[AfterReady[AfterBlock[Header[Read Frame]]]].
 split;[exact AfterReady|split;[exact AfterBlock|split;[exact Header|split;[exact Read|split;[exact Frame|split]]]]].
 - intros other Bound Different;apply(work_block_field_other m 71 base(W 3)offset value other Ready Block Offset Bound Different).
 - intros index Outside;apply(work_block_field_outside m 71 base(W 3)offset value index Ready Block Offset Outside).
Qed.
End AguaLFrontInductiveRuleWrite.
Print Assumptions AguaLFrontInductiveRuleWrite.ind_rule_write.
