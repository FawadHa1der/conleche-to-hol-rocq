(** The checked word-push prefix is exactly appendRecord, including the
    successful capacity guards and unchanged input/result locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaWordPushCode AguaLArenaWordPushHead
  AguaLArenaWordPushSlot AguaLArenaWordPushInsert AguaLArenaWordPushMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaAppend
  AguaLArenaAppendContracts AguaLArenaWordPushCode AguaLArenaWordPushHead AguaLArenaWordPushSlot
  AguaLArenaWordPushInsert AguaLArenaWordPushMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordPushPrefix.
Local Opaque U W add mul sub.
Theorem word_push_prefix p k schema tail s r final : SchemaWF schema -> recordWidth schema=W 1 ->
  step p k (wordPushHead (recordArray schema) (slotArray schema) (countAddress schema)
    (wordPushInsert (recordArray schema) (slotArray schema) (countAddress schema) tail)) s=Ok (r,final) ->
  exists mid,heap mid=appendRecord schema (heap s) (locals s 0) [locals s 1] (locals s 2) (count schema (heap s) (locals s 0)) (locals s 1) /\
    locals mid 0=locals s 0 /\ locals mid 1=locals s 1 /\ locals mid 2=locals s 2 /\
    locals mid 3=count schema (heap s) (locals s 0) /\ PushRoom schema (heap s) (locals s 0) /\
    step p k tail mid=Ok (r,final).
Proof.
  intros WF Width Run.
  destruct (word_push_head p k (recordArray schema) (slotArray schema) (countAddress schema) _ s r final Run)
    as [c [g [Count [Header [Cap [Room Writes]]]]]].
  assert (C:count schema (heap s) (locals s 0)=c) by (unfold count,readWord,getD; rewrite Count; reflexivity).
  destruct (word_push_insert p k (recordArray schema) (slotArray schema) (countAddress schema) _
    (wordPushHeadState s c g) r final Writes) as [offset [generation [Record [Offset [Generation Tail]]]]].
  exists (wordPushInsertState (recordArray schema) (slotArray schema) (countAddress schema)
    (wordPushHeadState s c g) offset generation); rewrite C; split.
  - apply word_push_memory; assumption.
  - split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [|exact Tail].
    cbn [wordPushHeadState setLoc locals heap Nat.eqb] in Record; unfold bound in Record; apply Z.ltb_lt in Record.
    apply Z.leb_gt in Cap; change (U c<67108864) in Cap.
    unfold PushRoom; rewrite C,Width,one_unsigned; split; [unfold nodeCapacity; destruct (wideRecords schema); lia|lia].
Qed.
Print Assumptions word_push_prefix.
End AguaLArenaWordPushPrefix.
