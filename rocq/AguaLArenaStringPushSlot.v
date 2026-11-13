(** Checked execution of the actual two-word string-name push's two slot writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaStringPushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaStringPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushSlot.
Definition stringPushSlotAddress s offset := add (add offset (W 2)) (mul (locals s 5) (W 2)).
Definition stringPushSlotMemory s offset generation :=
  set64 (set64 (heap s) (tierA 36 (locals s 0)) (stringPushSlotAddress s offset)
    (add (add (mul generation (locals s 0)) (locals s 6)) (W 1)))
    (tierA 36 (locals s 0)) (add (stringPushSlotAddress s offset) (W 1)) (locals s 10).
Definition stringPushSlotState s offset generation :=
  setHeap (setLoc s 11 (add offset (W 2))) (stringPushSlotMemory s offset generation).
Local Opaque U W.
Theorem string_push_slot p k s r t : step p k (stringPushSlot) s=Ok (r,t) ->
  exists offset generation,
    getZ (words (heap s) (tierA 36 (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation /\
    r=Normal /\ t=stringPushSlotState s offset generation.
Proof.
  unfold stringPushSlot; cbn [step evalE evalBin bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA 36 (locals s 0))) (U (W 1))) as [offset|] eqn:Offset;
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
Print Assumptions string_push_slot.
End AguaLArenaStringPushSlot.
