(** Packed and separate pair records supply the existing record/key frame
    contracts directly from their concrete field accessors. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaAppendContracts AguaLArenaPackKey AguaLArenaPairFind AguaLArenaPairFields.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaAppendContracts
  AguaLArenaPackKey AguaLArenaPairFind AguaLArenaPairFields.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairContracts.
Definition PairAccessFrame schema (lo hi:mem->word->word->word) := forall m mf t i,
  (forall f,U f<U (recordWidth schema) -> field schema mf t i f=field schema m t i f) ->
  lo mf t i=lo m t i /\ hi mf t i=hi m t i.
Definition PairStore D kind schema lo hi hashKey m on persistent scratch :=
  StoreRelation (word*word) D kind schema pairEq
    (fun m t i key=>lo m t i=fst key /\ hi m t i=snd key)
    (fun m t i=>hashKey (lo m t i) (hi m t i))
    (fun m t i key=>U (lo m t i)<4294967296 /\ U (hi m t i)<4294967296 /\ key=packKey (lo m t i) (hi m t i))
    m on persistent scratch.
Local Opaque U W.
Theorem packed_access_frame schema : 0<U (recordWidth schema) ->
  PairAccessFrame schema (packedFieldLow schema) (packedFieldHigh schema).
Proof.
  intros Width m mf t i Fields; unfold packedFieldLow,packedFieldHigh.
  rewrite Fields by (rewrite zero_unsigned; exact Width); split; reflexivity.
Qed.
Theorem separate_access_frame schema : 1<U (recordWidth schema) ->
  PairAccessFrame schema (separateFieldLow schema) (separateFieldHigh schema).
Proof.
  intros Width m mf t i Fields; unfold separateFieldLow,separateFieldHigh.
  rewrite !Fields by (rewrite zero_unsigned || rewrite one_unsigned; lia); split; reflexivity.
Qed.
Theorem pair_record_frame schema lo hi hashKey : PairAccessFrame schema lo hi ->
  RecordFrame (word*word) schema (fun m t i key=>lo m t i=fst key /\ hi m t i=snd key)
    (fun m t i=>hashKey (lo m t i) (hi m t i)).
Proof.
  intros Access m mf t i Outside Fields; destruct (Access m mf t i Fields) as [Low High]; rewrite Low,High; auto.
Qed.
Theorem pair_key_frame schema lo hi hashKey : PairAccessFrame schema lo hi ->
  KeyFrame schema (fun m t i=>hashKey (lo m t i) (hi m t i))
    (fun m t i key=>U (lo m t i)<4294967296 /\ U (hi m t i)<4294967296 /\ key=packKey (lo m t i) (hi m t i)).
Proof.
  intros Access m mf t i Fields Hash key; destruct (Access m mf t i Fields) as [Low High]; rewrite Low,High; auto.
Qed.
Print Assumptions pair_record_frame.
End AguaLArenaPairContracts.
