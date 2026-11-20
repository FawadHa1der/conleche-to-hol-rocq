(** Successful execution of all three universe-list record words, the passed hash,
    occupied fingerprint slot and count update. Every store remains checked. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushSlot.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaUniverseListPushCode AguaLArenaUniverseListPushSlot.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaUniverseListPushInsert.
Definition universeListPushRecordMemory s :=
  set64 (set64 (set64 (heap s) (tierA 39 (locals s 0)) (locals s 6) (locals s 1))
    (tierA 39 (locals s 0)) (add (locals s 6) (W 1)) (locals s 2))
    (tierA 39 (locals s 0)) (add (locals s 6) (W 2)) (locals s 3).
Definition universeListPushRecordState s := setLoc (setHeap s (universeListPushRecordMemory s)) 16 (locals s 3).
Definition universeListPushInsertState s offset generation :=
  let mid:=universeListPushSlotState (universeListPushRecordState s) offset generation in
  setHeap mid (set64 (heap mid) (tier0 1)
    (add (W 40) (W (Z.land (U (locals s 0)) 1))) (add (locals s 5) (W 1))).
Local Opaque U W.
Theorem universe_list_push_insert p k tail s r t : step p k (universeListPushInsert tail) s=Ok (r,t) ->
  exists offset generation,
    getZ (words (heap (universeListPushRecordState s)) (tierA 40 (locals s 0))) (U (W 1))=Some offset /\
    getZ (words (heap (universeListPushRecordState s)) (tier0 1)) (U (W 62))=Some generation /\
    step p k tail (universeListPushInsertState s offset generation)=Ok (r,t).
Proof.
  unfold universeListPushInsert; cbn [step evalE evalBin bind].
  repeat match goal with
  | |- context[if bound ?i ?xs then _ else _]=>
      destruct (bound i xs) eqn:?; cbn [bind step evalE evalBin setHeap locals heap]; try discriminate
  end.
  cbn [universeListPushHash step evalE bind].
  match goal with |- context[step p k universeListPushSlot ?mid] =>
    change (step p k universeListPushSlot mid) with (step p k universeListPushSlot (universeListPushRecordState s)) end.
  destruct (step p k universeListPushSlot (universeListPushRecordState s)) as [[signal mid]|err] eqn:Slot;
    cbn [bind]; [|discriminate].
  destruct (universe_list_push_slot p k (universeListPushRecordState s) signal mid Slot)
    as [offset [generation [Offset [Generation [Signal Output]]]]]; subst signal mid.
  cbn [step evalE evalBin bind universeListPushSlotState universeListPushSlotMemory universeListPushSlotAddress
    universeListPushRecordState universeListPushRecordMemory setHeap setLoc locals heap Nat.eqb].
  repeat match goal with
  | |- context[if bound ?i ?xs then _ else _]=>destruct (bound i xs) eqn:?; cbn [bind]; try discriminate
  end.
  intro Run; exists offset,generation; repeat split; try assumption; exact Run.
Qed.
Print Assumptions universe_list_push_insert.
End AguaLArenaUniverseListPushInsert.
