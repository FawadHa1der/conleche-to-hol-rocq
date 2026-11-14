(** Each successful escape tail preserves physical room and all old pool
    bytes.  The proof uses the actual emitter check, including its failure
    branch, rather than a bound on future source output. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
  AguaLFrontPoolAppendFrame AguaLFrontPoolRoom AguaLFrontUtf8Model
  AguaLFrontEscapeModel AguaLFrontEscapeCursor.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolPrefix
  AguaLFrontPoolAppendFrame AguaLFrontPoolRoom AguaLFrontUtf8Model
  AguaLFrontEscapeModel AguaLFrontEscapeCursor.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTailRoom.
Local Opaque word byte U W add sub eqb escapeOneModel utf8PutModel.
Theorem escape_tail_room m top ending index count cursor :
  U top<2199023255552 -> PoolSmall m -> PoolRoom m top count ->
  escapeTailModel m top ending index count=Some cursor ->
  PoolRoom(escapeMemory cursor)top(escapeCount cursor) /\
  PoolPrefixAgree m(escapeMemory cursor)top.
Proof.
  intros Top Small Room;unfold escapeTailModel;destruct(U index<?U ending).
  - destruct(escapeOneModel m ending index)as[|ok[|cp[|next rest]]]eqn:Decode;try discriminate.
    destruct rest;try discriminate;destruct(eqb ok(W 0));[discriminate|].
    destruct(utf8PutModel m top count cp)as[[advanced final]|]eqn:Write;[|discriminate].
    destruct(U next<=?U index);[discriminate|].
    intro Run;injection Run as C;subst cursor;cbn[escapeMemory escapeCount].
    destruct(utf8_room_checked m top count cp advanced final Top Small Room Write)as[Count[Capacity Next]].
    split;[exact Next|eapply utf8_put_pool_prefix;eassumption].
  - intro Run;injection Run as C;subst cursor;split;[exact Room|apply pool_prefix_reflexive].
Qed.
Print Assumptions escape_tail_room.
End AguaLFrontTailRoom.
