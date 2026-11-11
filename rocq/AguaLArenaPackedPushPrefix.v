(** The checked packed-pair push prefix is exactly appendRecord, including the
    successful capacity guards and unchanged input/result locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaAppend AguaLArenaPackKey AguaLArenaAppendContracts AguaLArenaPackedPushCode AguaLArenaPackedPushHead
  AguaLArenaPackedPushSlot AguaLArenaPackedPushInsert AguaLArenaPackedPushMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaAppend AguaLArenaPackKey
  AguaLArenaAppendContracts AguaLArenaPackedPushCode AguaLArenaPackedPushHead AguaLArenaPackedPushSlot
  AguaLArenaPackedPushInsert AguaLArenaPackedPushMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedPushPrefix.
Local Opaque U W add mul sub.
Theorem packed_push_prefix p k schema cap tail s r final : SchemaWF schema -> recordWidth schema=W 1 -> U cap=nodeCapacity schema ->
  step p k (packedPushHead (recordArray schema) (slotArray schema) (countAddress schema) cap
    (packedPushInsert (recordArray schema) (slotArray schema) (countAddress schema) tail)) s=Ok (r,final) ->
  exists mid,heap mid=appendRecord schema (heap s) (locals s 0) [packKey (locals s 1) (locals s 2)] (locals s 3) (count schema (heap s) (locals s 0)) (packKey (locals s 1) (locals s 2)) /\
    locals mid 0=locals s 0 /\ locals mid 1=locals s 1 /\ locals mid 2=locals s 2 /\
    locals mid 3=locals s 3 /\
    locals mid 4=count schema (heap s) (locals s 0) /\ PushRoom schema (heap s) (locals s 0) /\
    step p k tail mid=Ok (r,final).
Proof.
  intros WF Width Capacity Run.
  destruct (packed_push_head p k (recordArray schema) (slotArray schema) (countAddress schema) cap _ s r final Run)
    as [c [g [Count [Header [Cap [Room Writes]]]]]].
  assert (C:count schema (heap s) (locals s 0)=c) by (unfold count,readWord,getD; rewrite Count; reflexivity).
  destruct (packed_push_insert p k (recordArray schema) (slotArray schema) (countAddress schema) _
    (packedPushHeadState s c g) r final Writes) as [offset [generation [Record [Offset [Generation Tail]]]]].
  exists (packedPushInsertState (recordArray schema) (slotArray schema) (countAddress schema)
    (packedPushHeadState s c g) offset generation); rewrite C; split.
  - apply packed_push_memory; assumption.
  - split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [|exact Tail].
    cbn [packedPushHeadState setLoc locals heap Nat.eqb] in Record; unfold bound in Record; apply Z.ltb_lt in Record.
    apply Z.leb_gt in Cap; rewrite Capacity in Cap.
    unfold PushRoom; rewrite C,Width,one_unsigned; split; lia.
Qed.
Print Assumptions packed_push_prefix.
End AguaLArenaPackedPushPrefix.
