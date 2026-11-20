(** Successful actual capacity checks supply the exact count, slot header
    and two-word record room test before any storage mutation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTriplePushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaTripleExprLayout AguaLArenaTripleFindCode AguaLArenaTriplePushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTriplePushHead.
Definition triplePushHeadState s c g:=setLoc(setLoc(setLoc s 5 c)6(mul c(W 2)))8 g.
Local Opaque U W.
Theorem triple_push_head kind p k tail s r t:step p k(triplePushHead kind tail)s=Ok(r,t)->
 exists c g,getZ(words(heap s)(tier0 1))(U(add(tripleCountAddress kind)(locals s 0)))=Some c /\
 getZ(words(heap s)(tierA(tripleSlotArray kind)(locals s 0)))(U(W 0))=Some g /\
 (U(W 67108864)<=?U c)=false /\
 (U(len64(heap s)(tierA(tripleRecordArray kind)(locals s 0)))<?U(mul(add c(W 1))(W 2)))=false /\
 step p k tail(triplePushHeadState s c g)=Ok(r,t).
Proof.
 unfold triplePushHead;cbn[step evalE bind evalBin];unfold ld64,checked.
 destruct(getZ(words(heap s)(tier0 1))(U(add(tripleCountAddress kind)(locals s 0))))as[c|]eqn:Count;
 cbn[bind setLoc heap locals Nat.eqb evalC evalCmp evalE step];[|discriminate].
 destruct(U(W 67108864)<=?U c)eqn:Cap;cbn[bind step evalE evalC evalCmp setLoc heap locals Nat.eqb];[discriminate|].
 cbn[evalBin];fold mul add.
 destruct(U(len64(heap s)(tierA(tripleRecordArray kind)(locals s 0)))<?U(mul(add c(W 1))(W 2)))eqn:Room;
 cbn[bind step evalE setLoc heap locals Nat.eqb];[discriminate|].
 destruct(getZ(words(heap s)(tierA(tripleSlotArray kind)(locals s 0)))(U(W 0)))as[g|]eqn:Header;cbn[bind];[|discriminate].
 intro Run;exists c,g;repeat split;try assumption;reflexivity.
Qed.
End AguaLArenaTriplePushHead.
Print Assumptions AguaLArenaTriplePushHead.triple_push_head.
