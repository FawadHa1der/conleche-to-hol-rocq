(** Publishing an actual nested-list pointer/count pair preserves the owned
    enclosing record; the second offset is derived without machine wrap. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveRecordOwnership.
Import ListNotations X64Words AguaL AguaLFrontInductiveNListIdsMemory AguaLFrontInductiveRecordOwnership.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecordPair.
Local Opaque U W add.
Theorem record_pair_preserved m kind base size offset vector count:
 U kind<>3->RecordOwned m base size->U offset+2<=U size->
 RecordPreserved m(indNListIdsMemory m kind base offset vector count)base size.
Proof.
 intros Kind Owned Fits;pose proof(U_range offset)as OffsetRange;pose proof(U_range size)as SizeRange.
 assert(First:U offset<U size)by lia.
 assert(Second:U(add offset(W 1))<U size).
 { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small by lia;lia. }
 unfold indNListIdsMemory.
 pose proof(proj1(record_field_preserved m kind base size offset vector Kind Owned First))as Start.
 pose proof(proj1(record_field_preserved _ kind base size(add offset(W 1))count Kind(record_preserved_owned _ _ _ _ Start)Second))as End.
 eapply record_preserved_trans;[exact Start|exact End].
Qed.
End AguaLFrontInductiveRecordPair.
Print Assumptions AguaLFrontInductiveRecordPair.record_pair_preserved.
