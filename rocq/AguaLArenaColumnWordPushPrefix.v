(** The checked word-push prefix is exactly appendRecord, including the
    successful capacity guards and unchanged input/result locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaColumnWordPushCode AguaLArenaColumnWordPushHead
  AguaLArenaColumnWordPushSlot AguaLArenaColumnWordPushInsert AguaLArenaColumnWordPushMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaAppend
  AguaLArenaAppendContracts AguaLArenaColumnWordPushCode AguaLArenaColumnWordPushHead AguaLArenaColumnWordPushSlot
  AguaLArenaColumnWordPushInsert AguaLArenaColumnWordPushMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnWordPushPrefix.
Local Opaque U W add mul sub.
Theorem column_word_push_prefix p k schema col tail s r final : SchemaWF schema -> recordWidth schema=W 1 ->
  step p k (columnWordPushHead (recordArray schema) (slotArray schema) (countAddress schema) col
    (columnWordPushInsert (recordArray schema) (slotArray schema) (countAddress schema) tail)) s=Ok (r,final) ->
  exists mid,heap mid=appendRecord schema (heap s) (locals s 0) [locals s 1] (locals s 2) (count schema (heap s) (locals s 0)) (locals s 1) /\
    locals mid 0=locals s 0 /\ locals mid 1=locals s 1 /\ locals mid 2=locals s 2 /\
    locals mid 3=count schema (heap s) (locals s 0) /\ locals mid 5=locals s 5 /\ PushRoom schema (heap s) (locals s 0) /\
    step p k tail mid=Ok (r,final).
Proof.
  intros WF Width Run.
  destruct (column_word_push_head p k (recordArray schema) (slotArray schema) (countAddress schema) col _ s r final Run)
    as [c [g [Count [Header [Cap [Room [ColumnRoom Writes]]]]]]].
  assert (C:count schema (heap s) (locals s 0)=c) by (unfold count,readWord,getD; rewrite Count; reflexivity).
  destruct (column_word_push_insert p k (recordArray schema) (slotArray schema) (countAddress schema) _
    (columnWordPushHeadState s c g) r final Writes) as [offset [generation [Record [Offset [Generation Tail]]]]].
  exists (columnWordPushInsertState (recordArray schema) (slotArray schema) (countAddress schema)
    (columnWordPushHeadState s c g) offset generation); rewrite C; split.
  - apply column_word_push_memory; assumption.
  - split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [|exact Tail].
    cbn [columnWordPushHeadState setLoc locals heap Nat.eqb] in Record; unfold bound in Record; apply Z.ltb_lt in Record.
    apply Z.leb_gt in Cap; change (U c<67108864) in Cap.
    unfold PushRoom; rewrite C,Width,one_unsigned; split; [unfold nodeCapacity; destruct (wideRecords schema); lia|lia].
Qed.
Print Assumptions column_word_push_prefix.
End AguaLArenaColumnWordPushPrefix.
