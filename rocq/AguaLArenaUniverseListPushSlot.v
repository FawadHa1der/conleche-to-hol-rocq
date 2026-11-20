(** Checked execution of the actual two-word universe-list push's two slot writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaUniverseListPushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaUniverseListPushCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPushSlot.
Definition universeListPushSlotAddress s offset := add (add offset (W 2)) (mul (locals s 4) (W 2)).
Definition universeListPushSlotMemory s offset generation :=
  set64 (set64 (heap s) (tierA 40 (locals s 0)) (universeListPushSlotAddress s offset)
    (add (add (mul generation (locals s 0)) (locals s 5)) (W 1)))
    (tierA 40 (locals s 0)) (add (universeListPushSlotAddress s offset) (W 1)) (locals s 16).
Definition universeListPushSlotState s offset generation :=
  setHeap (setLoc s 17 (add offset (W 2))) (universeListPushSlotMemory s offset generation).
Local Opaque U W.
Theorem universe_list_push_slot p k s r t : step p k (universeListPushSlot) s=Ok (r,t) ->
  exists offset generation,
    getZ (words (heap s) (tierA 40 (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation /\
    r=Normal /\ t=universeListPushSlotState s offset generation.
Proof.
  unfold universeListPushSlot; cbn [step evalE evalBin bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA 40 (locals s 0))) (U (W 1))) as [offset|] eqn:Offset;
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
Print Assumptions universe_list_push_slot.
End AguaLArenaUniverseListPushSlot.
