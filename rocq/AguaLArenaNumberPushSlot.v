(** Checked execution of the actual two-word numeric-name push's two slot writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaNumberPushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaNumberPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushSlot.
Definition numberPushSlotAddress s offset := add (add offset (W 2)) (mul (locals s 3) (W 2)).
Definition numberPushSlotMemory s offset generation :=
  set64 (set64 (heap s) (tierA 38 (locals s 0)) (numberPushSlotAddress s offset)
    (add (add (mul generation (locals s 0)) (locals s 4)) (W 1)))
    (tierA 38 (locals s 0)) (add (numberPushSlotAddress s offset) (W 1)) (locals s 8).
Definition numberPushSlotState s offset generation :=
  setHeap (setLoc s 9 (add offset (W 2))) (numberPushSlotMemory s offset generation).
Local Opaque U W.
Theorem number_push_slot p k s r t : step p k (numberPushSlot) s=Ok (r,t) ->
  exists offset generation,
    getZ (words (heap s) (tierA 38 (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation /\
    r=Normal /\ t=numberPushSlotState s offset generation.
Proof.
  unfold numberPushSlot; cbn [step evalE evalBin bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA 38 (locals s 0))) (U (W 1))) as [offset|] eqn:Offset;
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
Print Assumptions number_push_slot.
End AguaLArenaNumberPushSlot.
