(** Actual packed-plus-wide record stores followed by fingerprint-slot and
    count writes; the resulting memory is explicit and all loads are checked. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaPackKey AguaLArenaTripleExprLayout
 AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTriplePushHash AguaLArenaTriplePushSlot.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaPackKey AguaLArenaTripleExprLayout
 AguaLArenaTripleAppend AguaLArenaTripleFindCode AguaLArenaTriplePushCode AguaLArenaTriplePushHash AguaLArenaTriplePushSlot.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTriplePushInsert.
Definition triplePushRecordMemory kind s:=set64
 (set64(heap s)(tierA(tripleRecordArray kind)(locals s 0))(locals s 6)
 (packKey(locals s 1)(triplePackedSecond kind(locals s 2)(locals s 3))))
 (tierA(tripleRecordArray kind)(locals s 0))(add(locals s 6)(W 1))(tripleWideValue kind(locals s 2)(locals s 3)).
Definition triplePushRecordState kind s:=triplePushHashState(setHeap s(triplePushRecordMemory kind s)).
Definition triplePushInsertState kind s offset generation:=
 let mid:=triplePushSlotState kind(triplePushRecordState kind s)offset generation in
 setHeap mid(set64(heap mid)(tier0 1)(add(tripleCountAddress kind)(W(Z.land(U(locals s 0))1)))(add(locals s 5)(W 1))).
Local Opaque U W.
Theorem triple_push_insert kind p k tail s r t:step p k(triplePushInsert kind tail)s=Ok(r,t)->
 exists offset generation,
 getZ(words(heap(triplePushRecordState kind s))(tierA(tripleSlotArray kind)(locals s 0)))(U(W 1))=Some offset /\
 getZ(words(heap(triplePushRecordState kind s))(tier0 1))(U(W 62))=Some generation /\
 step p k tail(triplePushInsertState kind s offset generation)=Ok(r,t).
Proof.
 destruct kind;unfold triplePushInsert,triplePushPacked,triplePushWide;
 cbn[step evalE bind evalBin];fold add;
 repeat match goal with
 | |-context[if bound ?i ?xs then _ else _]=>destruct(bound i xs)eqn:?;cbn[bind step evalE setHeap locals];try discriminate
 end;
 rewrite triple_push_hash;cbn[bind];
 match goal with|-context[step p k(triplePushSlot ?kind)?start]=>
 change(step p k(triplePushSlot kind)start)with(step p k(triplePushSlot kind)(triplePushRecordState kind s));
 destruct(step p k(triplePushSlot kind)(triplePushRecordState kind s))as[[signal mid]|err]eqn:Slot;
 cbn[bind];[|discriminate];
 destruct(triple_push_slot kind p k(triplePushRecordState kind s)signal mid Slot)
 as[offset[generation[Offset[Generation[Signal Output]]]]];subst signal mid
 end;
 cbn[step evalE evalBin bind triplePushSlotState triplePushSlotMemory triplePushSlotAddress triplePushRecordState
 triplePushHashState triplePushRecordMemory triplePackedSecond tripleWideValue setHeap setLoc locals heap Nat.eqb];
 repeat match goal with
 | |-context[if bound ?i ?xs then _ else _]=>destruct(bound i xs)eqn:?;cbn[bind];try discriminate
 end;
 intro Run;exists offset,generation;repeat split;try assumption;exact Run.
Qed.
End AguaLArenaTriplePushInsert.
Print Assumptions AguaLArenaTriplePushInsert.triple_push_insert.
