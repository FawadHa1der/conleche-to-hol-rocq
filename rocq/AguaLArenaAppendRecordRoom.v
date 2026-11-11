(** The source push room checks imply that every new record field is in
    bounds; the concrete append writes all of its supplied fields. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaAppend
  AguaLArenaAppendContracts AguaLArenaAppendFields.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaAppend
  AguaLArenaAppendContracts AguaLArenaAppendFields.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaAppendRecordRoom.
Local Opaque U W.
Theorem push_room_field s m t f : SchemaWF s -> PushRoom s m t -> U f<U (recordWidth s) ->
  bound (address s (count s m t) f) (words m (tierA (recordArray s) t))=true.
Proof.
  intros WF [Cap Room] F; assert (Small:U (count s m t)<1073741824) by (unfold nodeCapacity in Cap; destruct (wideRecords s); lia).
  unfold bound; apply Z.ltb_lt; rewrite address_value by assumption; nia.
Qed.
Theorem append_complete_field s m t vs j q f : SchemaWF s -> PushRoom s m t -> U f<U (recordWidth s) ->
  Z.of_nat (List.length vs)=U (recordWidth s) ->
  field s (appendRecord s m t vs j (count s m t) q) t (count s m t) f=getD (W 0) vs (U f).
Proof.
  intros WF Room F Length; apply append_field_new; try assumption.
  - destruct Room as [Cap Rest]; unfold nodeCapacity in Cap; destruct (wideRecords s); lia.
  - apply push_room_field; assumption.
Qed.
Print Assumptions append_complete_field.
End AguaLArenaAppendRecordRoom.
