(** Checked record, slot and count writes of the original nullary push body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaNullaryPushCode AguaLArenaNullaryPushSlot.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaNullaryPushCode AguaLArenaNullaryPushSlot.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryPushInsert.
Definition pushRecordState ra s := setLoc (setHeap s (set64 (heap s) (tierA ra (locals s 0)) (locals s 3) (W 0))) 6 (W 0).
Definition pushInsertState ra sa ca s offset generation :=
  let mid:=pushSlotState sa (pushRecordState ra s) offset generation in
  setHeap mid (set64 (heap mid) (tier0 1)
    (add ca (W (Z.land (U (locals s 0)) 1))) (add (locals s 2) (W 1))).
Local Opaque U W.
Theorem nullary_push_insert p k ra sa ca tail s r t :
  step p k (nullaryPushInsert ra sa ca tail) s=Ok (r,t) -> exists offset generation,
    bound (locals s 3) (words (heap s) (tierA ra (locals s 0)))=true /\
    getZ (words (heap (pushRecordState ra s)) (tierA sa (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap (pushRecordState ra s)) (tier0 1)) (U (W 62))=Some generation /\
    step p k tail (pushInsertState ra sa ca s offset generation)=Ok (r,t).
Proof.
  unfold nullaryPushInsert; cbn [step evalE bind].
  destruct (bound (locals s 3) (words (heap s) (tierA ra (locals s 0)))) eqn:Record;
    cbn [bind step evalE]; [|discriminate].
  fold (pushRecordState ra s).
  destruct (step p k (nullaryPushSlot sa) (pushRecordState ra s)) as [[signal mid]|err] eqn:Slot;
    cbn [bind]; [|discriminate].
  destruct (nullary_push_slot p k sa (pushRecordState ra s) signal mid Slot)
    as [offset [generation [Offset [Generation [Signal Output]]]]]; subst signal mid.
  cbn [step evalE evalBin bind pushSlotState pushSlotMemory pushSlotAddress pushRecordState
    setHeap setLoc locals heap Nat.eqb].
  repeat match goal with
  | |- context[if bound ?i ?xs then _ else _] => destruct (bound i xs) eqn:?; cbn [bind]; try discriminate
  end.
  intro Run; exists offset,generation; repeat split; try assumption; exact Run.
Qed.
Print Assumptions nullary_push_insert.
End AguaLArenaNullaryPushInsert.
