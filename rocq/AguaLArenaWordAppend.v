(** All record/key/hash append obligations for a one-word constructor are
    consequences of actual record writes; no instance contract is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordAppend.
Definition WordStore D kind schema hashKey m on persistent scratch :=
  StoreRelation word D kind schema eqb (fun m t i key=>field schema m t i (W 0)=key)
    (fun m t i=>hashKey (field schema m t i (W 0)))
    (fun m t i key=>key=field schema m t i (W 0)) m on persistent scratch.
Theorem word_eq_law : EqbLaw eqb.
Proof. intros a b; apply eqb_spec. Qed.
Local Opaque U W.
Theorem word_record_frame schema hashKey : recordWidth schema=W 1 ->
  RecordFrame word schema (fun m t i key=>field schema m t i (W 0)=key)
    (fun m t i=>hashKey (field schema m t i (W 0))).
Proof.
  intros Width m m' t i Outside Fields; rewrite (Fields (W 0)) by (rewrite Width,zero_unsigned,one_unsigned; lia).
  split; [auto|reflexivity].
Qed.
Theorem word_key_frame schema hashKey : recordWidth schema=W 1 ->
  KeyFrame schema (fun m t i=>hashKey (field schema m t i (W 0)))
    (fun m t i key=>key=field schema m t i (W 0)).
Proof.
  intros Width m m' t i Fields Hash key Key; rewrite (Fields (W 0)) by (rewrite Width,zero_unsigned,one_unsigned; lia); exact Key.
Qed.
Theorem word_new_record schema hashKey m key : SchemaWF schema -> recordWidth schema=W 1 ->
  NewRecord word schema (fun m t i key=>field schema m t i (W 0)=key)
    (fun m t i=>hashKey (field schema m t i (W 0)))
    (fun m t i q=>q=field schema m t i (W 0)) m [key] key (hashKey key) key.
Proof.
  intros WF Width t j T Room Closed.
  assert (Field:field schema (appendRecord schema m t [key] j (count schema m t) key) t (count schema m t) (W 0)=key).
  { rewrite append_complete_field; try assumption; [reflexivity|rewrite Width,zero_unsigned,one_unsigned; lia|rewrite Width,one_unsigned; reflexivity]. }
  rewrite Field; repeat split; reflexivity.
Qed.
Print Assumptions word_new_record.
End AguaLArenaWordAppend.
