(** Successful actual writes establish the room required by logical insertion. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaAppendContracts AguaLArenaNullaryPushCode AguaLArenaNullaryPushHead AguaLArenaNullaryPushInsert.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaAppendContracts AguaLArenaNullaryPushCode AguaLArenaNullaryPushHead AguaLArenaNullaryPushInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryPushRoom.
Local Opaque U W.
Theorem nullary_push_room p k schema growth s r final :
  recordWidth schema=W 1 -> count schema (heap s) (locals s 0)=W 0 ->
  step p k (nullaryPushBody (recordArray schema) (slotArray schema) (countAddress schema) growth) s=Ok (r,final) ->
  PushRoom schema (heap s) (locals s 0).
Proof.
  intros Width Empty Run; unfold nullaryPushBody in Run.
  destruct (nullary_push_head p k (recordArray schema) (slotArray schema) (countAddress schema) _ s r final Run)
    as [c [g [Count [Header [Cap [Room Writes]]]]]].
  assert (Zero:c=W 0) by (unfold count,readWord,getD in Empty; rewrite Count in Empty; exact Empty).
  subst c.
  destruct (nullary_push_insert p k (recordArray schema) (slotArray schema) (countAddress schema) _
    (pushHeadState s (W 0) g) r final Writes) as [offset [generation [Record Rest]]].
  cbn [pushHeadState setLoc locals heap Nat.eqb] in Record; unfold bound in Record;
    rewrite zero_unsigned in Record; apply Z.ltb_lt in Record.
  unfold PushRoom; rewrite Empty,Width,zero_unsigned,one_unsigned; split.
  - unfold nodeCapacity; destruct (wideRecords schema); lia.
  - lia.
Qed.
Print Assumptions nullary_push_room.
End AguaLArenaNullaryPushRoom.
