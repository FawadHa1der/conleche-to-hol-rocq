(** Named reserved-vector ranges avoid the four final literal writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState
 AguaLFrontLowArrayFrame AguaLRomNamePins AguaLRomNamesPins AguaLReservedPinWrites AguaLReservedPinReadback.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameLevelState
 AguaLFrontLowArrayFrame AguaLRomNamePins AguaLRomNamesPins AguaLReservedPinWrites AguaLReservedPinReadback.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLReservedPinFrame.
Fixpoint ReservedNameSlotsSafe base count:=match count with
 |O=>True
 |Datatypes.S rest=>W 0<>base/\W 52<>base/\W 53<>base/\W 54<>base/\ReservedNameSlotsSafe(add base(W 1))rest
 end.
Local Opaque U W.
Theorem reserved_names_safe_range base count:
 0<U base->U base+Z.of_nat count<wordModulus->
 (U base+Z.of_nat count<=52\/55<=U base)->ReservedNameSlotsSafe base count.
Proof.
 revert base;induction count as[|count IH];intros base Positive Limit Range;[exact I|].
 rewrite Nat2Z.inj_succ in Limit,Range.
 assert(Different:forall value, (value=0\/value=52\/value=53\/value=54)->W value<>base).
 { intros value Which Same;apply(f_equal U)in Same;destruct Which as[->|[->|[->| ->]]];
   cbn[List.length]in *;rewrite U_W in Same;cbn in Same;lia. }
 split;[apply Different;auto|split;[apply Different;auto|split;[apply Different;auto|split;[apply Different;auto|]]]].
 assert(Add:U(add base(W 1))=U base+1).
 { rewrite add_unsigned;change((U base+1)mod wordModulus=U base+1);apply Z.mod_small;lia. }
 apply IH;rewrite Add;lia.
Qed.
Theorem reserved_name_pin_frame names levels m listValue zeroValue sortValue index name:
 NameLevelState names levels m->W 0<>index->W 52<>index->W 53<>index->W 54<>index->
 NamePinAt m index name->NamePinAt(reservedPinHeap m listValue zeroValue sortValue)index name.
Proof.
 intros Shared A B C D Meaning.
 exact(name_pin_extend names names levels levels m(reservedPinHeap m listValue zeroValue sortValue)index name
 Shared(low_array_shared names levels m _ (reserved_pin_low_arrays m listValue zeroValue sortValue)Shared)
 (fun _ _ Old=>Old)(reserved_pin_other m listValue zeroValue sortValue index A B C D)Meaning).
Qed.
Theorem reserved_names_frame names levels m listValue zeroValue sortValue base values:
 NameLevelState names levels m->ReservedNameSlotsSafe base(List.length values)->NamesPinned m base values->
 NamesPinned(reservedPinHeap m listValue zeroValue sortValue)base values.
Proof.
 intros Shared;revert base;induction values as[|name rest IH];intros base Safe Pinned;[exact I|].
 destruct Safe as(A & B & C & D & Tail);destruct Pinned as[Head More];split.
 - exact(reserved_name_pin_frame names levels m listValue zeroValue sortValue base name Shared A B C D Head).
 - exact(IH _ Tail More).
Qed.
End AguaLReservedPinFrame.
Print Assumptions AguaLReservedPinFrame.reserved_names_frame.
