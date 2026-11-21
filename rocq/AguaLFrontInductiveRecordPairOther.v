(** Two-word nested-list publication retains every other field of its
    enclosing allocated record, with both write addresses proved in range. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveRecordOwnership.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveRecordOwnership.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecordPairOther.
Local Opaque U W add.
Theorem record_pair_other m kind base size offset vector count other:
 U kind<>3->RecordOwned m base size->U offset+2<=U size->U other<U size->offset<>other->add offset(W 1)<>other->
 readWord(indNListIdsMemory m kind base offset vector count)(tier0 70)(add base other)=readWord m(tier0 70)(add base other).
Proof.
 intros Kind Owned Fits Other Different FirstDifferent;pose proof(U_range offset);pose proof(U_range size).
 assert(First:U offset<U size)by lia.
 assert(Second:U(add offset(W 1))<U size).
 { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small by lia;lia. }
 destruct(record_field_preserved m kind base size offset vector Kind Owned First)as[Start[Read Retained]].
 destruct(record_field_preserved _ kind base size(add offset(W 1))count Kind(record_preserved_owned _ _ _ _ Start)Second)
 as[End[ReadLast RetainedLast]].
 unfold indNListIdsMemory;rewrite RetainedLast,Retained by assumption;reflexivity.
Qed.
End AguaLFrontInductiveRecordPairOther.
Print Assumptions AguaLFrontInductiveRecordPairOther.record_pair_other.
