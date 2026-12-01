(** The actual four final reserved-vector writes and their enforced bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchemaArrays AguaLFrontLowArrayFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchemaArrays AguaLFrontLowArrayFrame.
Unset Implicit Arguments.
Module AguaLReservedPinWrites.
Definition reservedPinWrites:=Seq(St64 128(Const(W 52))(Var 1))
 (Seq(St64 128(Const(W 53))(Var 2))
 (Seq(St64 128(Const(W 54))(Var 4))
 (Seq(St64 128(Const(W 0))(Const(W 1)))(Return[Const(W 0)])))).
Definition reservedListWrite m listValue:=set64 m(tier0 128)(W 52)listValue.
Definition reservedZeroWrite m listValue zeroValue:=set64(reservedListWrite m listValue)(tier0 128)(W 53)zeroValue.
Definition reservedSortWrite m listValue zeroValue sortValue:=set64(reservedZeroWrite m listValue zeroValue)(tier0 128)(W 54)sortValue.
Definition reservedPinHeap m listValue zeroValue sortValue:=set64(reservedSortWrite m listValue zeroValue sortValue)(tier0 128)(W 0)(W 1).
Local Opaque U W set64.
Theorem reserved_pin_writes p k s signal final:
 step p k reservedPinWrites s=Ok(signal,final)->
 signal=Returned[W 0]/\final=State(reservedPinHeap(heap s)(locals s 1)(locals s 2)(locals s 4))(locals s)/\
 bound(W 52)(words(heap s)(tier0 128))=true/\
 bound(W 53)(words(reservedListWrite(heap s)(locals s 1))(tier0 128))=true/\
 bound(W 54)(words(reservedZeroWrite(heap s)(locals s 1)(locals s 2))(tier0 128))=true/\
 bound(W 0)(words(reservedSortWrite(heap s)(locals s 1)(locals s 2)(locals s 4))(tier0 128))=true.
Proof.
 cbn[reservedPinWrites step evalE evalArgs bind setHeap heap locals];intro Run.
 destruct(bound(W 52)(words(heap s)(tier0 128)))eqn:B52;cbn[bind setHeap heap locals]in Run;[|discriminate].
 fold(reservedListWrite(heap s)(locals s 1))in Run.
 destruct(bound(W 53)(words(reservedListWrite(heap s)(locals s 1))(tier0 128)))eqn:B53;cbn[bind setHeap heap locals]in Run;[|discriminate].
 fold(reservedZeroWrite(heap s)(locals s 1)(locals s 2))in Run.
 destruct(bound(W 54)(words(reservedZeroWrite(heap s)(locals s 1)(locals s 2))(tier0 128)))eqn:B54;cbn[bind setHeap heap locals]in Run;[|discriminate].
 fold(reservedSortWrite(heap s)(locals s 1)(locals s 2)(locals s 4))in Run.
 destruct(bound(W 0)(words(reservedSortWrite(heap s)(locals s 1)(locals s 2)(locals s 4))(tier0 128)))eqn:B0;cbn[bind setHeap heap locals]in Run;[|discriminate].
 injection Run as Signal Final;subst signal final;repeat split;reflexivity.
Qed.
Theorem reserved_pin_low_arrays m listValue zeroValue sortValue:
 LowArrayFrame m(reservedPinHeap m listValue zeroValue sortValue).
Proof.
 intros a Low;unfold reservedPinHeap,reservedSortWrite,reservedZeroWrite,reservedListWrite.
 repeat rewrite(pin_store_low_arrays _ _ _ a Low);reflexivity.
Qed.
End AguaLReservedPinWrites.
Print Assumptions AguaLReservedPinWrites.reserved_pin_writes.
