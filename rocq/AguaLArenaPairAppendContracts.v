(** Concrete pair-record append obligations, including the exact checked
    packed-key bounds.  Neither record/hash preservation nor new-key fidelity
    is assumed by the packed and separate specializations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaTable
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom AguaLArenaPackKey
  AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaTable
  AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom AguaLArenaPackKey
  AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairAppendContracts.
Theorem pair_eq_law : EqbLaw pairEq.
Proof.
  intros [a b] [c d]; unfold pairEq; cbn [fst snd]; rewrite andb_true_iff,!eqb_spec.
  split; [intros [-> ->]; reflexivity|intro Same; inversion Same; auto].
Qed.
Local Opaque U W packKey.
Theorem packed_new_record schema hashKey m a b : SchemaWF schema -> recordWidth schema=W 1 ->
  U a<4294967296 -> U b<4294967296 ->
  NewRecord (word*word) schema
    (fun m t i key=>packedFieldLow schema m t i=fst key /\ packedFieldHigh schema m t i=snd key)
    (fun m t i=>hashKey (packedFieldLow schema m t i) (packedFieldHigh schema m t i))
    (fun m t i q=>U (packedFieldLow schema m t i)<4294967296 /\
      U (packedFieldHigh schema m t i)<4294967296 /\ q=packKey (packedFieldLow schema m t i) (packedFieldHigh schema m t i))
    m [packKey a b] (a,b) (hashKey a b) (packKey a b).
Proof.
  intros WF Width A B t j T Room Closed.
  assert (Field:field schema (appendRecord schema m t [packKey a b] j (count schema m t) (packKey a b))
    t (count schema m t) (W 0)=packKey a b).
  { rewrite append_complete_field; try assumption;
      [reflexivity|rewrite Width,zero_unsigned,one_unsigned; lia|rewrite Width,one_unsigned; reflexivity]. }
  unfold packedFieldLow,packedFieldHigh; rewrite Field,pack_key_low,pack_key_high by assumption.
  cbn [fst snd]; repeat split; assumption || reflexivity.
Qed.
Theorem separate_new_record schema hashKey m a b : SchemaWF schema -> recordWidth schema=W 2 ->
  U a<4294967296 -> U b<4294967296 ->
  NewRecord (word*word) schema
    (fun m t i key=>separateFieldLow schema m t i=fst key /\ separateFieldHigh schema m t i=snd key)
    (fun m t i=>hashKey (separateFieldLow schema m t i) (separateFieldHigh schema m t i))
    (fun m t i q=>U (separateFieldLow schema m t i)<4294967296 /\
      U (separateFieldHigh schema m t i)<4294967296 /\ q=packKey (separateFieldLow schema m t i) (separateFieldHigh schema m t i))
    m [a;b] (a,b) (hashKey a b) (packKey a b).
Proof.
  intros WF Width A B t j T Room Closed.
  assert (WidthValue:U (recordWidth schema)=2) by (rewrite Width; reflexivity).
  assert (Low:field schema (appendRecord schema m t [a;b] j (count schema m t) (packKey a b)) t (count schema m t) (W 0)=a).
  { rewrite append_complete_field; try assumption;
      [reflexivity|rewrite WidthValue,zero_unsigned; lia|rewrite WidthValue; reflexivity]. }
  assert (High:field schema (appendRecord schema m t [a;b] j (count schema m t) (packKey a b)) t (count schema m t) (W 1)=b).
  { rewrite append_complete_field; try assumption;
      [reflexivity|rewrite WidthValue,one_unsigned; lia|rewrite WidthValue; reflexivity]. }
  unfold separateFieldLow,separateFieldHigh; rewrite Low,High; cbn [fst snd]; repeat split; assumption || reflexivity.
Qed.
Print Assumptions packed_new_record.
Print Assumptions separate_new_record.
End AguaLArenaPairAppendContracts.
