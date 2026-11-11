(** Checked execution of the actual derived-column word push's two slot writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaColumnWordPushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaColumnWordPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnWordPushSlot.
Definition columnWordPushSlotAddress s offset := add (add offset (W 2)) (mul (locals s 2) (W 2)).
Definition columnWordPushSlotMemory sa s offset generation :=
  set64 (set64 (heap s) (tierA sa (locals s 0)) (columnWordPushSlotAddress s offset)
    (add (add (mul generation (locals s 0)) (locals s 3)) (W 1)))
    (tierA sa (locals s 0)) (add (columnWordPushSlotAddress s offset) (W 1)) (locals s 11).
Definition columnWordPushSlotState sa s offset generation :=
  setHeap (setLoc s 12 (add offset (W 2))) (columnWordPushSlotMemory sa s offset generation).
Local Opaque U W.
Theorem column_word_push_slot p k sa s r t : step p k (columnWordPushSlot sa) s=Ok (r,t) ->
  exists offset generation,
    getZ (words (heap s) (tierA sa (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation /\
    r=Normal /\ t=columnWordPushSlotState sa s offset generation.
Proof.
  unfold columnWordPushSlot; cbn [step evalE evalBin bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA sa (locals s 0))) (U (W 1))) as [offset|] eqn:Offset;
    cbn [bind setLoc heap locals Nat.eqb]; [|discriminate].
  destruct (getZ (words (heap s) (tier0 1)) (U (W 62))) as [generation|] eqn:Generation;
    cbn [bind]; [|discriminate].
  repeat match goal with
  | |- context[if bound ?i ?xs then _ else _] =>
      destruct (bound i xs) eqn:?; cbn [bind step evalE evalBin setHeap heap locals setLoc Nat.eqb]; try discriminate
  end.
  intro Run; injection Run as Signal Output; subst r t.
  exists offset,generation; repeat split; reflexivity.
Qed.
Print Assumptions column_word_push_slot.
End AguaLArenaColumnWordPushSlot.
