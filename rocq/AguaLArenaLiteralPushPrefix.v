(** All original checked literal record, slot and count writes realize the
    complete logical append memory, with capacity derived from execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaLiteralPushCode AguaLArenaLiteralPushHead AguaLArenaLiteralPushSlot AguaLArenaLiteralPushInsert AguaLArenaLiteralPushMemory AguaLArenaLiteralPushRoom.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaLiteralPushCode AguaLArenaLiteralPushHead AguaLArenaLiteralPushSlot AguaLArenaLiteralPushInsert AguaLArenaLiteralPushMemory AguaLArenaLiteralPushRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralPushPrefix.
Local Opaque U W.
Theorem literal_push_prefix kind p k tail s r final:
 step p k(literalPushHead(literalPushInsert kind tail))s=Ok(r,final)->
 exists mid,heap mid=appendRecord(constructorSchema CLit)(heap s)(locals s 0)[kind;locals s 1;locals s 2;locals s 3]
 (locals s 4)(count(constructorSchema CLit)(heap s)(locals s 0))(locals s 3) /\
 locals mid 0=locals s 0 /\locals mid 5=count(constructorSchema CLit)(heap s)(locals s 0) /\
 PushRoom(constructorSchema CLit)(heap s)(locals s 0) /\step p k tail mid=Ok(r,final).
Proof.
 intro Run;destruct(literal_push_head p k _ s r final Run)as[c[g[Count[Header[Cap[Room Writes]]]]]].
 assert(C:count(constructorSchema CLit)(heap s)(locals s 0)=c).
 { unfold count,readWord,getD;cbn[constructorSchema countAddress];rewrite Count;reflexivity. }
 destruct(literal_push_insert kind p k _ (literalPushHeadState s c g)r final Writes)as[offset[generation[Offset[Generation Tail]]]].
 exists(literalPushInsertState kind(literalPushHeadState s c g)offset generation);split.
 - rewrite C;apply literal_push_memory;assumption.
 - split;[reflexivity|split;[now rewrite C|split;[|exact Tail]]].
   apply literal_push_room;rewrite C;[apply Z.leb_gt in Cap;exact Cap|apply Z.leb_gt in Room;exact Room].
Qed.
End AguaLArenaLiteralPushPrefix.
Print Assumptions AguaLArenaLiteralPushPrefix.literal_push_prefix.
