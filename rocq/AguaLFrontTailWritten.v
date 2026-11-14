(** Exact output trace and appended physical contents of every successful
    escape tail.  Actual decoder and writer failures are retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontPoolRoom AguaLFrontPoolWritten
  AguaLFrontUtf8Written AguaLFrontUtf8Model AguaLFrontEscapeModel AguaLFrontEscapeCursor AguaLFrontOutputTrace.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontPoolRoom AguaLFrontPoolWritten
  AguaLFrontUtf8Written AguaLFrontUtf8Model AguaLFrontEscapeModel AguaLFrontEscapeCursor AguaLFrontOutputTrace.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTailWritten.
Local Opaque word byte U W add sub eqb utf8PutModel escapeOneModel utf8Words.
Theorem escape_tail_written m top ending index count old cursor :
  U top<2199023255552 -> PoolSmall m -> PoolRoom m top count ->
  U count=Z.of_nat(List.length old) -> PoolWritten m top old ->
  escapeTailModel m top ending index count=Some cursor ->
  exists emitted,escapeTailOutput m ending index=Some emitted /\
    U(escapeCount cursor)=Z.of_nat(List.length(old++emitted)) /\
    PoolWritten(escapeMemory cursor)top(old++emitted).
Proof.
  intros Top Small Room Count Written;unfold escapeTailModel,escapeTailOutput;destruct(U index<?U ending).
  - destruct(escapeOneModel m ending index)as[|ok[|cp[|next rest]]]eqn:Decode;try discriminate.
    destruct rest;try discriminate;destruct(eqb ok(W 0));[discriminate|].
    destruct(utf8PutModel m top count cp)as[[advanced final]|]eqn:Write;[|discriminate].
    destruct(U next<=?U index);[discriminate|].
    intro Run;injection Run as C;subst cursor;cbn[escapeMemory escapeCount].
    exists(utf8Words cp);split;[reflexivity|eapply utf8_put_written;eassumption].
  - intro Run;injection Run as C;subst cursor;exists[];rewrite app_nil_r;split;[reflexivity|auto].
Qed.
Print Assumptions escape_tail_written.
End AguaLFrontTailWritten.
