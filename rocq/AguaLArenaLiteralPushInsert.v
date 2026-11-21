(** Successful execution of all four shared literal record words, the passed hash,
    occupied fingerprint slot and count update. Every store remains checked. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaLiteralPushCode AguaLArenaLiteralPushSlot.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaLiteralPushCode AguaLArenaLiteralPushSlot.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLiteralPushInsert.
Section LiteralKind.
Variable kind:word.
Definition literalPushRecordMemory s := set64
  (set64 (set64 (set64 (heap s) (tierA 2 (locals s 0)) (locals s 6) kind)
    (tierA 2 (locals s 0)) (add (locals s 6) (W 1)) (locals s 1))
    (tierA 2 (locals s 0)) (add (locals s 6) (W 2)) (locals s 2))
    (tierA 2 (locals s 0)) (add (locals s 6) (W 3)) (locals s 3).
Definition literalPushRecordState s := setLoc (setHeap s (literalPushRecordMemory s)) 9 (locals s 3).
Definition literalPushInsertState s offset generation :=
  let mid:=literalPushSlotState (literalPushRecordState s) offset generation in
  setHeap mid (set64 (heap mid) (tier0 1)
    (add (W 2) (W (Z.land (U (locals s 0)) 1))) (add (locals s 5) (W 1))).
Local Opaque U W.
Theorem literal_push_insert p k tail s r t : step p k (literalPushInsert kind tail) s=Ok (r,t) ->
  exists offset generation,
    getZ (words (heap (literalPushRecordState s)) (tierA 3 (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap (literalPushRecordState s)) (tier0 1)) (U (W 62))=Some generation /\
    step p k tail (literalPushInsertState s offset generation)=Ok (r,t).
Proof.
  unfold literalPushInsert; cbn [step evalE evalBin bind].
  repeat match goal with
  | |- context[if bound ?i ?xs then _ else _]=>
      destruct (bound i xs) eqn:?; cbn [bind step evalE evalBin setHeap locals heap]; try discriminate
  end.
  cbn [literalPushHash step evalE bind].
  match goal with |- context[step p k literalPushSlot ?mid] =>
    change (step p k literalPushSlot mid) with (step p k literalPushSlot (literalPushRecordState s)) end.
  destruct (step p k literalPushSlot (literalPushRecordState s)) as [[signal mid]|err] eqn:Slot;
    cbn [bind]; [|discriminate].
  destruct (literal_push_slot p k (literalPushRecordState s) signal mid Slot)
    as [offset [generation [Offset [Generation [Signal Output]]]]]; subst signal mid.
  cbn [step evalE evalBin bind literalPushSlotState literalPushSlotMemory literalPushSlotAddress
    literalPushRecordState literalPushRecordMemory setHeap setLoc locals heap Nat.eqb].
  repeat match goal with
  | |- context[if bound ?i ?xs then _ else _]=>destruct (bound i xs) eqn:?; cbn [bind]; try discriminate
  end.
  intro Run; exists offset,generation; repeat split; try assumption; exact Run.
Qed.
Print Assumptions literal_push_insert.
End LiteralKind.
End AguaLArenaLiteralPushInsert.
