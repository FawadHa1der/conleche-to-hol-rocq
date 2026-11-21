(** A nested field preserves every other cell of its enclosing physical
    record, across both child allocations and the final two-cell publish. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecordPairOther AguaLFrontInductiveNListIdsMemory
 AguaLFrontInductiveRecListEnvironment AguaLFrontInductiveNestedEnvironment.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock
 AguaLFrontInductiveRecordOwnership AguaLFrontInductiveRecordPairOther AguaLFrontInductiveNListIdsMemory
 AguaLFrontInductiveRecListEnvironment AguaLFrontInductiveNestedEnvironment.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveNestedOther.
Local Opaque U W add.
Theorem nested_pair_other m middle kind parent size offset vector count other:
 RecordOwned m parent size->RecListPreserved m middle->U kind<>3->U offset+2<=U size->
 U other<U size->offset<>other->add offset(W 1)<>other->
 readWord(indNListIdsMemory middle kind parent offset vector count)(tier0 70)(add parent other)=
 readWord m(tier0 70)(add parent other).
Proof.
 intros Owned Preserved Kind Fits Bound First Second.
 rewrite(record_pair_other middle kind parent size offset vector count other Kind
 (record_owned_grown m middle parent size Owned Preserved)Fits Bound First Second).
 apply(rec_list_record_prefix _ _ Preserved).
 exact(proj1(proj2(work_block_address m 70 parent size other(proj1 Owned)(proj2 Owned)Bound))).
Qed.
End AguaLFrontInductiveNestedOther.
Print Assumptions AguaLFrontInductiveNestedOther.nested_pair_other.
