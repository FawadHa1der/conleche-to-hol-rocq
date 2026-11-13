(** Source level tables connected to actual finite physical arena readback.
    Inserting a level preserves all old decoded entries through the independently
    proved footprint of the exact frontend table operations. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdFresh
  AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontDecodedIds AguaLFrontDecodedCalls
  AguaLArenaNameLevelState AguaLArenaLevelStores AguaLFrontIdFrame AguaLFrontLevelMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdFresh
  AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontDecodedIds AguaLFrontDecodedCalls
  AguaLArenaNameLevelState AguaLArenaLevelStores AguaLFrontIdFrame AguaLFrontLevelMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLevelTable.
Definition FrontLevelTable levels m handles values :=
  LevelStores levels m /\
  FrontSourceTable 65 (W 71) (MemoSchema 73 (W 66)) m handles /\
  DecodedIdTable (FrontLevelMeaning levels m) handles values.
Theorem front_level_table_get levels p fuel name findName state i returned final handles values :
  lookup p name=Some (exactFrontIdGet 65 (W 71) 73 findName) ->
  lookup p findName=Some (exactMemoFind (MemoSchema 73 (W 66))) ->
  FrontLevelTable levels (heap state) handles values ->
  invoke p (exec p fuel) name [i] state=Ok(returned,final) ->
  final=state /\ exists h value,returned=[h] /\ U h<4294967296 /\
    table_get values (wordId i)=Some value /\ FrontLevelMeaning levels (heap state) h value.
Proof.
  intros Get Find [Stores [Table Decoded]] Run.
  exact (front_decoded_get Syntax.Level (FrontLevelMeaning levels (heap state)) p fuel name 65 (W 71)
    (MemoSchema 73 (W 66)) findName state i returned final handles values Get Find Table Decoded Run).
Qed.
Theorem front_level_table_fresh levels p fuel name findName state i returned final handles values :
  lookup p name=Some (exactFrontIdFresh (W 71) findName) ->
  lookup p findName=Some (exactMemoFind (MemoSchema 73 (W 66))) ->
  FrontLevelTable levels (heap state) handles values ->
  invoke p (exec p fuel) name [i] state=Ok(returned,final) ->
  returned=[W 0] /\ final=state /\ table_bound values (wordId i)=false.
Proof.
  intros Fresh Find [Stores [Table Decoded]] Run.
  exact (front_decoded_fresh Syntax.Level (FrontLevelMeaning levels (heap state)) p fuel name 65 (W 71)
    (MemoSchema 73 (W 66)) findName state i returned final handles values Fresh Find Table Decoded Run).
Qed.
Theorem front_level_table_put names levels p fuel name findName putName state i h value returned final handles values :
  lookup p name=Some (exactFrontIdPut 65 (W 71) findName putName) ->
  lookup p findName=Some (exactMemoFind (MemoSchema 73 (W 66))) ->
  lookup p putName=Some (exactMemoPut (MemoSchema 73 (W 66)) (memoGrowBlock (MemoSchema 73 (W 66)))) ->
  NameLevelState names levels (heap state) -> FrontIdFrame (heap state) (heap final) ->
  FrontLevelTable levels (heap state) handles values -> FrontLevelMeaning levels (heap state) h value -> U h<4294967296 ->
  invoke p (exec p fuel) name [i;h] state=Ok(returned,final) ->
  returned=[W 0] /\ locals final=locals state /\ NameLevelState names levels (heap final) /\
  FrontLevelTable levels (heap final) ((wordId i,h)::handles) ((wordId i,value)::values).
Proof.
  intros PutFunction Find Put State Frame [Stores [Table Decoded]] Meaning Fits Run.
  pose proof (front_level_meaning_frame names levels _ _ State Frame) as Preserve.
  destruct (front_decoded_put Syntax.Level (FrontLevelMeaning levels (heap state)) (FrontLevelMeaning levels (heap final))
    p fuel name 65 (W 71) (MemoSchema 73 (W 66)) findName putName state i h value returned final handles values
    PutFunction Find Put ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    ltac:(discriminate) ltac:(discriminate) Table Decoded Preserve (Preserve h value Meaning) Fits Run)
    as [Returned [Locals [Updated Meanings]]].
  split;[exact Returned|split;[exact Locals|split;[exact (front_id_shared_state names levels _ _ Frame State)|]]].
  split;[exact (state_levels _ _ _ (front_id_shared_state names levels _ _ Frame State))|split;assumption].
Qed.
Print Assumptions front_level_table_put.
Print Assumptions front_level_table_get.
End AguaLFrontLevelTable.
