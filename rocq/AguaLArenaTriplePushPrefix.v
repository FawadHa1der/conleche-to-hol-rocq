(** Accepted real triple push prefixes supply exact append memory, derived
    room and the original return index, with no supplied child-call premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode
 AguaLArenaTriplePushCode AguaLArenaTriplePushHead AguaLArenaTriplePushInsert AguaLArenaTriplePushMemory AguaLArenaTriplePushRoom.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaTripleExprLayout AguaLArenaTripleAppend AguaLArenaTripleFindCode
 AguaLArenaTriplePushCode AguaLArenaTriplePushHead AguaLArenaTriplePushInsert AguaLArenaTriplePushMemory AguaLArenaTriplePushRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTriplePushPrefix.
Local Opaque U W.
Theorem triple_push_prefix kind p k tail s r final:
 step p k(triplePushHead kind(triplePushInsert kind tail))s=Ok(r,final)->
 exists mid,heap mid=appendRecord(constructorSchema(tripleExprConstructor kind))(heap s)(locals s 0)
 (tripleValues kind(locals s 1)(locals s 2)(locals s 3))(locals s 4)
 (count(constructorSchema(tripleExprConstructor kind))(heap s)(locals s 0))(fnvTriple(locals s 1)(locals s 2)(locals s 3)) /\
 locals mid 0=locals s 0 /\locals mid 5=count(constructorSchema(tripleExprConstructor kind))(heap s)(locals s 0) /\
 PushRoom(constructorSchema(tripleExprConstructor kind))(heap s)(locals s 0) /\step p k tail mid=Ok(r,final).
Proof.
 intro Run;destruct(triple_push_head kind p k _ s r final Run)as[c[g[Count[Header[Cap[Room Writes]]]]]].
 assert(C:count(constructorSchema(tripleExprConstructor kind))(heap s)(locals s 0)=c).
 { unfold count,readWord,getD;change(getZ(words(heap s)(tier0 1))(U(add(countAddress(constructorSchema(tripleExprConstructor kind)))(locals s 0)))=Some c)in Count;rewrite Count;reflexivity. }
 destruct(triple_push_insert kind p k _(triplePushHeadState s c g)r final Writes)as[offset[generation[Offset[Generation Tail]]]].
 exists(triplePushInsertState kind(triplePushHeadState s c g)offset generation);split.
 - rewrite C;apply triple_push_memory;assumption.
 - split;[destruct kind;reflexivity|];split;[rewrite C;destruct kind;reflexivity|];split;[|exact Tail].
   apply triple_push_room;rewrite C;apply Z.leb_gt in Cap;apply Z.ltb_ge in Room;[exact Cap|exact Room].
Qed.
End AguaLArenaTriplePushPrefix.
Print Assumptions AguaLArenaTriplePushPrefix.triple_push_prefix.
