(** The actual dind_alloc guards derive an unwrapped fresh interval. No
    allocation address or output-word bound is assumed independently. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontInductiveAllocCode.
Import X64Words AguaL AguaLArenaMemory AguaLFrontParamPutRoom AguaLFrontInductiveAllocCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveAllocGeometry.
Local Opaque U W add sub.
Theorem inductive_alloc_geometry m top size:
 ParamReady m->readWord m(tier0 68)(W 0)=top->
 U(inductiveAllocBase top)<=U(len64 m(tier0 68))->
 U size<=U(sub(len64 m(tier0 68))(inductiveAllocBase top))->
 U(inductiveAllocBase top)=U top+1 /\
 U(inductiveAllocTop top size)=U top+U size /\
 U top+U size<Z.of_nat(List.length(words m(tier0 68))).
Proof.
 intros[Small Ready]Header BaseRoom SizeRoom;unfold ParamSmall in Small;rewrite Header in Ready.
 assert(Length:U(len64 m(tier0 68))=Z.of_nat(List.length(words m(tier0 68)))).
 { unfold len64;rewrite U_W;apply Z.mod_small;lia. }
 assert(Base:U(inductiveAllocBase top)=U top+1).
 { unfold inductiveAllocBase;rewrite add_unsigned;change(U(W 1))with 1;apply Z.mod_small;pose proof(U_range top);lia. }
 rewrite Length,Base in BaseRoom.
 assert(Remaining:U(sub(len64 m(tier0 68))(inductiveAllocBase top))=Z.of_nat(List.length(words m(tier0 68)))-(U top+1)).
 { rewrite sub_unsigned,Length,Base;apply Z.mod_small;pose proof(U_range top);lia. }
 rewrite Remaining in SizeRoom.
 assert(Back:sub(inductiveAllocBase top)(W 1)=top).
 { apply U_injective;rewrite sub_unsigned,Base;change(U(W 1))with 1;replace(U top+1-1)with(U top)by lia;apply Z.mod_small;apply U_range. }
 split;[exact Base|split;[unfold inductiveAllocTop;rewrite Back,add_unsigned;apply Z.mod_small;pose proof(U_range top);pose proof(U_range size);lia|lia]].
Qed.
End AguaLFrontInductiveAllocGeometry.
Print Assumptions AguaLFrontInductiveAllocGeometry.inductive_alloc_geometry.
