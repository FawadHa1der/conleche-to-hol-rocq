(** Two in-range original record writes publish distinct exact values,
    using block ownership to derive both physical addresses without wrap. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveNListIdsReadback.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveRecordOwnership
 AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveNListIdsReadback.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecordPairRead.
Local Opaque U W add.
Theorem record_pair_read m kind base size offset first second:
 U kind<>3->RecordOwned m base size->U offset+2<=U size->
 readWord(indNListIdsMemory m kind base offset first second)(tier0 70)(add base offset)=first/\
 readWord(indNListIdsMemory m kind base offset first second)(tier0 70)(add base(add offset(W 1)))=second.
Proof.
 intros Kind Owned Fits;pose proof(U_range offset);pose proof(U_range size).
 assert(First:U offset<U size)by lia.
 assert(Second:U(add offset(W 1))<U size).
 { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small by lia;lia. }
 destruct(record_field_preserved m kind base size offset first Kind Owned First)as[FirstPreserved[FirstRead FirstOther]].
 destruct(record_field_preserved _ kind base size(add offset(W 1))second Kind(record_preserved_owned _ _ _ _ FirstPreserved)Second)
 as[SecondPreserved[SecondRead SecondOther]].
 unfold indNListIdsMemory;split;[|exact SecondRead].
 rewrite SecondOther;[exact FirstRead|exact First|apply ind_word_successor_distinct].
Qed.
End AguaLFrontInductiveRecordPairRead.
Print Assumptions AguaLFrontInductiveRecordPairRead.record_pair_read.
