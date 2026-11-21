(** The actual inductive workspace allocator guards derive an unwrapped fresh interval. No
    allocation address or output-word bound is assumed independently. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode.
Import X64Words AguaL AguaLArenaMemory AguaLFrontInductiveWorkCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkGeometry.
Local Opaque U W add sub.
Theorem work_alloc_geometry m array top size:
 WorkReady m array->readWord m(tier0 array)(W 0)=top->
 U(workAllocBase top)<=U(len64 m(tier0 array))->
 U size<=U(sub(len64 m(tier0 array))(workAllocBase top))->
 U(workAllocBase top)=U top+1 /\
 U(workAllocTop top size)=U top+U size /\
 U top+U size<Z.of_nat(List.length(words m(tier0 array))).
Proof.
 intros[Small Ready]Header BaseRoom SizeRoom;unfold WorkSmall in Small;rewrite Header in Ready.
 assert(Length:U(len64 m(tier0 array))=Z.of_nat(List.length(words m(tier0 array)))).
 { unfold len64;rewrite U_W;apply Z.mod_small;lia. }
 assert(Base:U(workAllocBase top)=U top+1).
 { unfold workAllocBase;rewrite add_unsigned;change(U(W 1))with 1;apply Z.mod_small;pose proof(U_range top);lia. }
 rewrite Length,Base in BaseRoom.
 assert(Remaining:U(sub(len64 m(tier0 array))(workAllocBase top))=Z.of_nat(List.length(words m(tier0 array)))-(U top+1)).
 { rewrite sub_unsigned,Length,Base;apply Z.mod_small;pose proof(U_range top);lia. }
 rewrite Remaining in SizeRoom.
 assert(Back:sub(workAllocBase top)(W 1)=top).
 { apply U_injective;rewrite sub_unsigned,Base;change(U(W 1))with 1;replace(U top+1-1)with(U top)by lia;apply Z.mod_small;apply U_range. }
 split;[exact Base|split;[unfold workAllocTop;rewrite Back,add_unsigned;apply Z.mod_small;pose proof(U_range top);pose proof(U_range size);lia|lia]].
Qed.
End AguaLFrontInductiveWorkGeometry.
Print Assumptions AguaLFrontInductiveWorkGeometry.work_alloc_geometry.
