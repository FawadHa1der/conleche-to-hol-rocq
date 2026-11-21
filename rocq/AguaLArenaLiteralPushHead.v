(** Actual shifted-capacity check and header reads for the shared literal
    record writer. The successful source guard is preserved exactly. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaLiteralPushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaLiteralPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralPushHead.
Definition literalPushHeadState s count header:=setLoc(setLoc(setLoc s 5 count)6(mul count(W 4)))8 header.
Local Opaque U W.
Theorem literal_push_head p k tail s r t:step p k(literalPushHead tail)s=Ok(r,t)->
 exists count header,getZ(words(heap s)(tier0 1))(U(add(W 2)(locals s 0)))=Some count /\
 getZ(words(heap s)(tierA 3(locals s 0)))(U(W 0))=Some header /\
 (U(W 67108864)<=?U count)=false /\
 (U(evalBin BShr(len64(heap s)(tierA 2(locals s 0)))(W 2))<=?U count)=false /\
 step p k tail(literalPushHeadState s count header)=Ok(r,t).
Proof.
 unfold literalPushHead;cbn[step evalE bind evalBin];unfold ld64,checked.
 destruct(getZ(words(heap s)(tier0 1))(U(add(W 2)(locals s 0))))as[count|]eqn:Count;
 cbn[bind setLoc heap locals Nat.eqb evalC evalCmp evalE step];[|discriminate].
 destruct(U(W 67108864)<=?U count)eqn:Cap;cbn[bind step evalE evalC evalCmp setLoc heap locals Nat.eqb];[discriminate|].
 destruct(U(evalBin BShr(len64(heap s)(tierA 2(locals s 0)))(W 2))<=?U count)eqn:Room;
 cbn[bind step evalE evalBin setLoc heap locals Nat.eqb];[discriminate|].
 destruct(getZ(words(heap s)(tierA 3(locals s 0)))(U(W 0)))as[header|]eqn:Header;cbn[bind];[|discriminate].
 intro Run;exists count,header;repeat split;try assumption;exact Run.
Qed.
End AguaLArenaLiteralPushHead.
Print Assumptions AguaLArenaLiteralPushHead.literal_push_head.
