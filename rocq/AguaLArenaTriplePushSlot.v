(** Checked execution of the actual two-word let/projection push's two slot writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaTriplePushCode AguaLArenaTripleExprLayout AguaLArenaTripleFindCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaTriplePushCode AguaLArenaTripleExprLayout AguaLArenaTripleFindCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTriplePushSlot.
Definition triplePushSlotAddress s offset := add (add offset (W 2)) (mul (locals s 4) (W 2)).
Definition triplePushSlotMemory kind s offset generation :=
  set64 (set64 (heap s) (tierA (tripleSlotArray kind) (locals s 0)) (triplePushSlotAddress s offset)
    (add (add (mul generation (locals s 0)) (locals s 5)) (W 1)))
    (tierA (tripleSlotArray kind) (locals s 0)) (add (triplePushSlotAddress s offset) (W 1)) (locals s 9).
Definition triplePushSlotState kind s offset generation :=
  setHeap (setLoc s 10 (add offset (W 2))) ((triplePushSlotMemory kind) s offset generation).
Local Opaque U W.
Theorem triple_push_slot kind p k s r t : step p k ((triplePushSlot kind)) s=Ok (r,t) ->
  exists offset generation,
    getZ (words (heap s) (tierA (tripleSlotArray kind) (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation /\
    r=Normal /\ t=(triplePushSlotState kind) s offset generation.
Proof.
  unfold triplePushSlot; cbn [step evalE evalBin bind]; unfold ld64,checked.
  destruct (getZ (words (heap s) (tierA (tripleSlotArray kind) (locals s 0))) (U (W 1))) as [offset|] eqn:Offset;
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
Print Assumptions triple_push_slot.
End AguaLArenaTriplePushSlot.
