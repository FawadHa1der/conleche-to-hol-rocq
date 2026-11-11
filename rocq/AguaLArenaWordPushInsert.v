(** Checked record, slot and count writes of the original one-word push body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaWordPushCode AguaLArenaWordPushSlot.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaWordPushCode AguaLArenaWordPushSlot.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordPushInsert.
Definition wordPushRecordState ra s := setLoc (setHeap s (set64 (heap s) (tierA ra (locals s 0)) (locals s 4) (locals s 1))) 7 (locals s 1).
Definition wordPushInsertState ra sa ca s offset generation :=
  let mid:=wordPushSlotState sa (wordPushRecordState ra s) offset generation in
  setHeap mid (set64 (heap mid) (tier0 1)
    (add ca (W (Z.land (U (locals s 0)) 1))) (add (locals s 3) (W 1))).
Local Opaque U W.
Theorem word_push_insert p k ra sa ca tail s r t :
  step p k (wordPushInsert ra sa ca tail) s=Ok (r,t) -> exists offset generation,
    bound (locals s 4) (words (heap s) (tierA ra (locals s 0)))=true /\
    getZ (words (heap (wordPushRecordState ra s)) (tierA sa (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap (wordPushRecordState ra s)) (tier0 1)) (U (W 62))=Some generation /\
    step p k tail (wordPushInsertState ra sa ca s offset generation)=Ok (r,t).
Proof.
  unfold wordPushInsert; cbn [step evalE bind].
  destruct (bound (locals s 4) (words (heap s) (tierA ra (locals s 0)))) eqn:Record;
    cbn [bind step evalE]; [|discriminate].
  cbn [setHeap locals].
  fold (wordPushRecordState ra s).
  destruct (step p k (wordPushSlot sa) (wordPushRecordState ra s)) as [[signal mid]|err] eqn:Slot;
    cbn [bind]; [|discriminate].
  destruct (word_push_slot p k sa (wordPushRecordState ra s) signal mid Slot)
    as [offset [generation [Offset [Generation [Signal Output]]]]]; subst signal mid.
  cbn [step evalE evalBin bind wordPushSlotState wordPushSlotMemory wordPushSlotAddress wordPushRecordState
    setHeap setLoc locals heap Nat.eqb].
  repeat match goal with
  | |- context[if bound ?i ?xs then _ else _] => destruct (bound i xs) eqn:?; cbn [bind]; try discriminate
  end.
  intro Run; exists offset,generation; repeat split; try assumption; exact Run.
Qed.
Print Assumptions word_push_insert.
End AguaLArenaWordPushInsert.
