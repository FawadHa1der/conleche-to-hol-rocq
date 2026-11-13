(** Successful execution of all four string record words, the passed hash,
    occupied fingerprint slot and count update. Every store remains checked. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaStringPushCode AguaLArenaStringPushSlot.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaStringPushCode AguaLArenaStringPushSlot.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushInsert.
Definition stringPushRecordMemory s := set64
  (set64 (set64 (set64 (heap s) (tierA 35 (locals s 0)) (locals s 7) (locals s 1))
    (tierA 35 (locals s 0)) (add (locals s 7) (W 1)) (locals s 2))
    (tierA 35 (locals s 0)) (add (locals s 7) (W 2)) (locals s 3))
    (tierA 35 (locals s 0)) (add (locals s 7) (W 3)) (locals s 4).
Definition stringPushRecordState s := setLoc (setHeap s (stringPushRecordMemory s)) 10 (locals s 4).
Definition stringPushInsertState s offset generation :=
  let mid:=stringPushSlotState (stringPushRecordState s) offset generation in
  setHeap mid (set64 (heap mid) (tier0 1)
    (add (W 36) (W (Z.land (U (locals s 0)) 1))) (add (locals s 6) (W 1))).
Local Opaque U W.
Theorem string_push_insert p k tail s r t : step p k (stringPushInsert tail) s=Ok (r,t) ->
  exists offset generation,
    getZ (words (heap (stringPushRecordState s)) (tierA 36 (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap (stringPushRecordState s)) (tier0 1)) (U (W 62))=Some generation /\
    step p k tail (stringPushInsertState s offset generation)=Ok (r,t).
Proof.
  unfold stringPushInsert; cbn [step evalE evalBin bind].
  repeat match goal with
  | |- context[if bound ?i ?xs then _ else _]=>
      destruct (bound i xs) eqn:?; cbn [bind step evalE evalBin setHeap locals heap]; try discriminate
  end.
  cbn [stringPushHash step evalE bind].
  match goal with |- context[step p k stringPushSlot ?mid] =>
    change (step p k stringPushSlot mid) with (step p k stringPushSlot (stringPushRecordState s)) end.
  destruct (step p k stringPushSlot (stringPushRecordState s)) as [[signal mid]|err] eqn:Slot;
    cbn [bind]; [|discriminate].
  destruct (string_push_slot p k (stringPushRecordState s) signal mid Slot)
    as [offset [generation [Offset [Generation [Signal Output]]]]]; subst signal mid.
  cbn [step evalE evalBin bind stringPushSlotState stringPushSlotMemory stringPushSlotAddress
    stringPushRecordState stringPushRecordMemory setHeap setLoc locals heap Nat.eqb].
  repeat match goal with
  | |- context[if bound ?i ?xs then _ else _]=>destruct (bound i xs) eqn:?; cbn [bind]; try discriminate
  end.
  intro Run; exists offset,generation; repeat split; try assumption; exact Run.
Qed.
Print Assumptions string_push_insert.
End AguaLArenaStringPushInsert.
