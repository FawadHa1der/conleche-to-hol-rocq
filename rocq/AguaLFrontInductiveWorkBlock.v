(** A workspace block is a physically allocated range below the real header.
    Every in-range field address is unwrapped, positive and in bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkBlock.
Definition WorkBlock m array base size:=
 0<U base/\U base+U size-1<=U(readWord m(tier0 array)(W 0)).
Local Opaque U W add.
Theorem work_block_allocated m final array base size:
 U base=U(readWord m(tier0 array)(W 0))+1->
 U(readWord final(tier0 array)(W 0))=U(readWord m(tier0 array)(W 0))+U size->WorkBlock final array base size.
Proof. intros Base Header;pose proof(U_range(readWord m(tier0 array)(W 0)));split;lia. Qed.
Theorem work_block_header_growth m final array base size:
 WorkBlock m array base size->U(readWord m(tier0 array)(W 0))<=U(readWord final(tier0 array)(W 0))->
 WorkBlock final array base size.
Proof. intros[Positive Span]Growth;split;[exact Positive|lia]. Qed.
Theorem work_block_address m array base size offset:
 WorkReady m array->WorkBlock m array base size->U offset<U size->
 U(add base offset)=U base+U offset/\0<U(add base offset)<=U(readWord m(tier0 array)(W 0))/\
 bound(add base offset)(words m(tier0 array))=true.
Proof.
 intros[Small Ready][Positive Block]Offset;unfold WorkSmall in Small;pose proof(U_range offset).
 assert(Address:U(add base offset)=U base+U offset).
 { rewrite add_unsigned;apply Z.mod_small;lia. }
 rewrite Address;split;[reflexivity|split;[lia|]].
 unfold bound;rewrite Address;apply Z.ltb_lt;lia.
Qed.
Theorem work_block_fields_distinct m array base size first second:
 WorkReady m array->WorkBlock m array base size->U first<U size->U second<U size->first<>second->
 add base first<>add base second.
Proof.
 intros Ready Block First Second Different Equal;apply(f_equal U)in Equal.
 rewrite(proj1(work_block_address m array base size first Ready Block First)),
 (proj1(work_block_address m array base size second Ready Block Second))in Equal.
 apply Different,U_injective;lia.
Qed.
End AguaLFrontInductiveWorkBlock.
Print Assumptions AguaLFrontInductiveWorkBlock.work_block_address.
