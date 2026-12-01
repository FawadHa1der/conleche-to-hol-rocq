(** The literal final writes expose exactly the four reserved values and retain
    every other vector cell. Every written-cell read uses its actual guard. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLBceFacts AguaLArenaSchemaArrays AguaLReservedPinWrites.
Import X64Words AguaL AguaLArenaMemory AguaLBceFacts AguaLArenaSchemaArrays AguaLReservedPinWrites.
Unset Implicit Arguments.
Module AguaLReservedPinReadback.
Theorem reserved_pin_other m listValue zeroValue sortValue index:
 W 0<>index->W 52<>index->W 53<>index->W 54<>index->
 readWord(reservedPinHeap m listValue zeroValue sortValue)(tier0 128)index=readWord m(tier0 128)index.
Proof.
 intros A B C D;unfold reservedPinHeap,reservedSortWrite,reservedZeroWrite,reservedListWrite.
 repeat rewrite read_word_set64_index by assumption;reflexivity.
Qed.
Theorem reserved_pin_list m listValue zeroValue sortValue:
 bound(W 52)(words m(tier0 128))=true->
 readWord(reservedPinHeap m listValue zeroValue sortValue)(tier0 128)(W 52)=listValue.
Proof.
 intro Bound;unfold reservedPinHeap,reservedSortWrite,reservedZeroWrite,reservedListWrite.
 rewrite read_word_set64_index by (intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate).
 rewrite read_word_set64_index by (intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate).
 rewrite read_word_set64_index by (intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate).
 rewrite read_word_set64,tier_eq_refl,eqb_refl,Bound;reflexivity.
Qed.
Theorem reserved_pin_zero m listValue zeroValue sortValue:
 bound(W 53)(words(reservedListWrite m listValue)(tier0 128))=true->
 readWord(reservedPinHeap m listValue zeroValue sortValue)(tier0 128)(W 53)=zeroValue.
Proof.
 intro Bound;unfold reservedPinHeap,reservedSortWrite,reservedZeroWrite.
 rewrite read_word_set64_index by (intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate).
 rewrite read_word_set64_index by (intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate).
 rewrite read_word_set64,tier_eq_refl,eqb_refl,Bound;reflexivity.
Qed.
Theorem reserved_pin_sort m listValue zeroValue sortValue:
 bound(W 54)(words(reservedZeroWrite m listValue zeroValue)(tier0 128))=true->
 readWord(reservedPinHeap m listValue zeroValue sortValue)(tier0 128)(W 54)=sortValue.
Proof.
 intro Bound;unfold reservedPinHeap,reservedSortWrite.
 rewrite read_word_set64_index by (intro Same;apply(f_equal U)in Same;vm_compute in Same;discriminate).
 rewrite read_word_set64,tier_eq_refl,eqb_refl,Bound;reflexivity.
Qed.
Theorem reserved_pin_flag m listValue zeroValue sortValue:
 bound(W 0)(words(reservedSortWrite m listValue zeroValue sortValue)(tier0 128))=true->
 readWord(reservedPinHeap m listValue zeroValue sortValue)(tier0 128)(W 0)=W 1.
Proof.
 intro Bound;unfold reservedPinHeap;rewrite read_word_set64,tier_eq_refl,eqb_refl,Bound;reflexivity.
Qed.
End AguaLReservedPinReadback.
Print Assumptions AguaLReservedPinReadback.reserved_pin_list.
Print Assumptions AguaLReservedPinReadback.reserved_pin_other.
