(** Checked record, slot and count writes of the original derived-column word push body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaColumnWordPushCode AguaLArenaColumnWordPushSlot.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaColumnWordPushCode AguaLArenaColumnWordPushSlot.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnWordPushInsert.
Definition columnWordPushRecordState ra s := setLoc (setHeap s (set64 (heap s) (tierA ra (locals s 0)) (locals s 4) (locals s 1))) 11 (locals s 1).
Definition columnWordPushInsertState ra sa ca s offset generation :=
  let mid:=columnWordPushSlotState sa (columnWordPushRecordState ra s) offset generation in
  setHeap mid (set64 (heap mid) (tier0 1)
    (add ca (W (Z.land (U (locals s 0)) 1))) (add (locals s 3) (W 1))).
Local Opaque U W.
Theorem column_word_push_insert p k ra sa ca tail s r t :
  step p k (columnWordPushInsert ra sa ca tail) s=Ok (r,t) -> exists offset generation,
    bound (locals s 4) (words (heap s) (tierA ra (locals s 0)))=true /\
    getZ (words (heap (columnWordPushRecordState ra s)) (tierA sa (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap (columnWordPushRecordState ra s)) (tier0 1)) (U (W 62))=Some generation /\
    step p k tail (columnWordPushInsertState ra sa ca s offset generation)=Ok (r,t).
Proof.
  unfold columnWordPushInsert; cbn [step evalE bind].
  destruct (bound (locals s 4) (words (heap s) (tierA ra (locals s 0)))) eqn:Record;
    cbn [bind step evalE]; [|discriminate].
  cbn [setHeap locals].
  fold (columnWordPushRecordState ra s).
  destruct (step p k (columnWordPushSlot sa) (columnWordPushRecordState ra s)) as [[signal mid]|err] eqn:Slot;
    cbn [bind]; [|discriminate].
  destruct (column_word_push_slot p k sa (columnWordPushRecordState ra s) signal mid Slot)
    as [offset [generation [Offset [Generation [Signal Output]]]]]; subst signal mid.
  cbn [step evalE evalBin bind columnWordPushSlotState columnWordPushSlotMemory columnWordPushSlotAddress columnWordPushRecordState
    setHeap setLoc locals heap Nat.eqb].
  repeat match goal with
  | |- context[if bound ?i ?xs then _ else _] => destruct (bound i xs) eqn:?; cbn [bind]; try discriminate
  end.
  intro Run; exists offset,generation; repeat split; try assumption; exact Run.
Qed.
Print Assumptions column_word_push_insert.
End AguaLArenaColumnWordPushInsert.
