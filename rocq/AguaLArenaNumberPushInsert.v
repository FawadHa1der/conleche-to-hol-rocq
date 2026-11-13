(** Checked two-word record append, fingerprint construction, slot insertion
    and count update, retaining their exact resulting memory/state. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaNumberPushCode
  AguaLArenaNumberPushHash AguaLArenaNumberPushSlot.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaNumberPushCode
  AguaLArenaNumberPushHash AguaLArenaNumberPushSlot.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushInsert.
Definition numberPushRecordMemory s := set64
  (set64 (heap s) (tierA 37 (locals s 0)) (locals s 5) (locals s 1))
  (tierA 37 (locals s 0)) (add (locals s 5) (W 1)) (locals s 2).
Definition numberPushRecordState s := numberPushHashState (setHeap s (numberPushRecordMemory s)).
Definition numberPushInsertState s offset generation :=
  let mid:=numberPushSlotState (numberPushRecordState s) offset generation in
  setHeap mid (set64 (heap mid) (tier0 1)
    (add (W 38) (W (Z.land (U (locals s 0)) 1))) (add (locals s 4) (W 1))).
Local Opaque U W.
Theorem number_push_insert p k tail s r t : step p k (numberPushInsert tail) s=Ok (r,t) ->
  exists offset generation,
    getZ (words (heap (numberPushRecordState s)) (tierA 38 (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap (numberPushRecordState s)) (tier0 1)) (U (W 62))=Some generation /\
    step p k tail (numberPushInsertState s offset generation)=Ok (r,t).
Proof.
  unfold numberPushInsert; cbn [step evalE bind].
  destruct (bound (locals s 5) (words (heap s) (tierA 37 (locals s 0)))) eqn:First;
    cbn [bind step evalE setHeap locals]; [|discriminate].
  cbn [evalBin setHeap heap locals]; fold add.
  destruct (bound (add (locals s 5) (W 1))
    (words (set64 (heap s) (tierA 37 (locals s 0)) (locals s 5) (locals s 1)) (tierA 37 (locals s 0)))) eqn:Second;
    cbn [bind step evalE setHeap locals]; [|discriminate].
  rewrite number_push_hash; cbn [bind].
  match goal with |- context [step p k numberPushSlot ?mid] =>
    change (step p k numberPushSlot mid) with (step p k numberPushSlot (numberPushRecordState s)) end.
  destruct (step p k numberPushSlot (numberPushRecordState s)) as [[signal mid]|err] eqn:Slot;
    cbn [bind]; [|discriminate].
  destruct (number_push_slot p k (numberPushRecordState s) signal mid Slot)
    as [offset [generation [Offset [Generation [Signal Output]]]]]; subst signal mid.
  cbn [step evalE evalBin bind numberPushSlotState numberPushSlotMemory numberPushSlotAddress numberPushRecordState
    numberPushHashState numberPushRecordMemory setHeap setLoc locals heap Nat.eqb].
  repeat match goal with
  | |- context[if bound ?i ?xs then _ else _]=>destruct (bound i xs) eqn:?; cbn [bind]; try discriminate
  end.
  intro Run; exists offset,generation; repeat split; try assumption; exact Run.
Qed.
Print Assumptions number_push_insert.
End AguaLArenaNumberPushInsert.
