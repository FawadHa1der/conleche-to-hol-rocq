(** The checked packed-pair push prefix is exactly appendRecord, including the
    successful capacity guards and unchanged input/result locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaAppend AguaLArenaPackKey AguaLArenaAppendContracts AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedPushHead
  AguaLArenaColumnPackedPushSlot AguaLArenaColumnPackedPushInsert AguaLArenaColumnPackedPushMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaAppend AguaLArenaPackKey
  AguaLArenaAppendContracts AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedPushHead AguaLArenaColumnPackedPushSlot
  AguaLArenaColumnPackedPushInsert AguaLArenaColumnPackedPushMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnPackedPushPrefix.
Local Opaque U W add mul sub.
Theorem column_packed_push_prefix p k schema cap col tail s r final : SchemaWF schema -> recordWidth schema=W 1 -> U cap=nodeCapacity schema ->
  step p k (columnPackedPushHead (recordArray schema) (slotArray schema) (countAddress schema) cap col
    (columnPackedPushInsert (recordArray schema) (slotArray schema) (countAddress schema) tail)) s=Ok (r,final) ->
  exists mid,heap mid=appendRecord schema (heap s) (locals s 0) [packKey (locals s 1) (locals s 2)] (locals s 3) (count schema (heap s) (locals s 0)) (packKey (locals s 1) (locals s 2)) /\
    locals mid 0=locals s 0 /\ locals mid 1=locals s 1 /\ locals mid 2=locals s 2 /\
    locals mid 3=locals s 3 /\
    locals mid 4=count schema (heap s) (locals s 0) /\ locals mid 6=locals s 6 /\ PushRoom schema (heap s) (locals s 0) /\
    step p k tail mid=Ok (r,final).
Proof.
  intros WF Width Capacity Run.
  destruct (column_packed_push_head p k (recordArray schema) (slotArray schema) (countAddress schema) cap col _ s r final Run)
    as [c [g [Count [Header [Cap [Room [ColumnRoom Writes]]]]]]].
  assert (C:count schema (heap s) (locals s 0)=c) by (unfold count,readWord,getD; rewrite Count; reflexivity).
  destruct (column_packed_push_insert p k (recordArray schema) (slotArray schema) (countAddress schema) _
    (columnPackedPushHeadState s c g) r final Writes) as [offset [generation [Record [Offset [Generation Tail]]]]].
  exists (columnPackedPushInsertState (recordArray schema) (slotArray schema) (countAddress schema)
    (columnPackedPushHeadState s c g) offset generation); rewrite C; split.
  - apply column_packed_push_memory; assumption.
  - split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [|exact Tail].
    cbn [columnPackedPushHeadState setLoc locals heap Nat.eqb] in Record; unfold bound in Record; apply Z.ltb_lt in Record.
    apply Z.leb_gt in Cap; rewrite Capacity in Cap.
    unfold PushRoom; rewrite C,Width,one_unsigned; split; lia.
Qed.
Print Assumptions column_packed_push_prefix.
End AguaLArenaColumnPackedPushPrefix.
