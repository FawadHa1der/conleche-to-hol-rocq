(** Checked record, slot and count writes of the original packed-pair push body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaPackKey AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedPushSlot.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaPackKey AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedPushSlot.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnPackedPushInsert.
Definition columnPackedPushRecordState ra s := setLoc (setHeap s (set64 (heap s) (tierA ra (locals s 0)) (locals s 5) (packKey (locals s 1) (locals s 2)))) 13 (packKey (locals s 1) (locals s 2)).
Definition columnPackedPushInsertState ra sa ca s offset generation :=
  let mid:=columnPackedPushSlotState sa (columnPackedPushRecordState ra s) offset generation in
  setHeap mid (set64 (heap mid) (tier0 1)
    (add ca (W (Z.land (U (locals s 0)) 1))) (add (locals s 4) (W 1))).
Local Opaque U W.
Theorem column_packed_push_insert p k ra sa ca tail s r t :
  step p k (columnPackedPushInsert ra sa ca tail) s=Ok (r,t) -> exists offset generation,
    bound (locals s 5) (words (heap s) (tierA ra (locals s 0)))=true /\
    getZ (words (heap (columnPackedPushRecordState ra s)) (tierA sa (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap (columnPackedPushRecordState ra s)) (tier0 1)) (U (W 62))=Some generation /\
    step p k tail (columnPackedPushInsertState ra sa ca s offset generation)=Ok (r,t).
Proof.
  unfold columnPackedPushInsert; cbn [step evalE evalBin packedKeyExpr bind].
  destruct (bound (locals s 5) (words (heap s) (tierA ra (locals s 0)))) eqn:Record;
    cbn [bind step evalE packedKeyExpr evalBin]; [|discriminate].
  cbn [setHeap locals].
  match goal with |- context[step p k (columnPackedPushSlot sa) ?st] =>
    change st with (columnPackedPushRecordState ra s) end.
  destruct (step p k (columnPackedPushSlot sa) (columnPackedPushRecordState ra s)) as [[signal mid]|err] eqn:Slot;
    cbn [bind]; [|discriminate].
  destruct (column_packed_push_slot p k sa (columnPackedPushRecordState ra s) signal mid Slot)
    as [offset [generation [Offset [Generation [Signal Output]]]]]; subst signal mid.
  cbn [step evalE evalBin bind columnPackedPushSlotState columnPackedPushSlotMemory columnPackedPushSlotAddress columnPackedPushRecordState
    setHeap setLoc locals heap Nat.eqb].
  repeat match goal with
  | |- context[if bound ?i ?xs then _ else _] => destruct (bound i xs) eqn:?; cbn [bind]; try discriminate
  end.
  intro Run; exists offset,generation; repeat split; try assumption; exact Run.
Qed.
Print Assumptions column_packed_push_insert.
End AguaLArenaColumnPackedPushInsert.
