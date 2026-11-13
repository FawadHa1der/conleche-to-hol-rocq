(** Source name tables connected to actual finite physical arena readback.
    Inserting a name preserves all old decoded entries through the independently
    proved footprint of the exact frontend table operations. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdFresh
  AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontDecodedIds AguaLFrontDecodedCalls
  AguaLArenaNameLevelState AguaLFrontIdFrame AguaLFrontNameMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdFresh
  AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontDecodedIds AguaLFrontDecodedCalls
  AguaLArenaNameLevelState AguaLFrontIdFrame AguaLFrontNameMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNameTable.
Definition FrontNameTable m handles values :=
  FrontSourceTable 64 (W 70) (MemoSchema 72 (W 64)) m handles /\
  DecodedIdTable (FrontNameMeaning m) handles values.
Theorem front_name_table_get p fuel name findName state i returned final handles values :
  lookup p name=Some (exactFrontIdGet 64 (W 70) 72 findName) ->
  lookup p findName=Some (exactMemoFind (MemoSchema 72 (W 64))) ->
  FrontNameTable (heap state) handles values ->
  invoke p (exec p fuel) name [i] state=Ok(returned,final) ->
  final=state /\ exists h value,returned=[h] /\ U h<4294967296 /\
    table_get values (wordId i)=Some value /\ FrontNameMeaning (heap state) h value.
Proof.
  intros Get Find [Table Decoded] Run.
  exact (front_decoded_get Syntax.Name (FrontNameMeaning (heap state)) p fuel name 64 (W 70)
    (MemoSchema 72 (W 64)) findName state i returned final handles values Get Find Table Decoded Run).
Qed.
Theorem front_name_table_fresh p fuel name findName state i returned final handles values :
  lookup p name=Some (exactFrontIdFresh (W 70) findName) ->
  lookup p findName=Some (exactMemoFind (MemoSchema 72 (W 64))) ->
  FrontNameTable (heap state) handles values ->
  invoke p (exec p fuel) name [i] state=Ok(returned,final) ->
  returned=[W 0] /\ final=state /\ table_bound values (wordId i)=false.
Proof.
  intros Fresh Find [Table Decoded] Run.
  exact (front_decoded_fresh Syntax.Name (FrontNameMeaning (heap state)) p fuel name 64 (W 70)
    (MemoSchema 72 (W 64)) findName state i returned final handles values Fresh Find Table Decoded Run).
Qed.
Theorem front_name_table_put names levels p fuel name findName putName state i h value returned final handles values :
  lookup p name=Some (exactFrontIdPut 64 (W 70) findName putName) ->
  lookup p findName=Some (exactMemoFind (MemoSchema 72 (W 64))) ->
  lookup p putName=Some (exactMemoPut (MemoSchema 72 (W 64)) (memoGrowBlock (MemoSchema 72 (W 64)))) ->
  NameLevelState names levels (heap state) -> FrontIdFrame (heap state) (heap final) ->
  FrontNameTable (heap state) handles values -> FrontNameMeaning (heap state) h value -> U h<4294967296 ->
  invoke p (exec p fuel) name [i;h] state=Ok(returned,final) ->
  returned=[W 0] /\ locals final=locals state /\ NameLevelState names levels (heap final) /\
  FrontNameTable (heap final) ((wordId i,h)::handles) ((wordId i,value)::values).
Proof.
  intros PutFunction Find Put State Frame [Table Decoded] Meaning Fits Run.
  pose proof (front_name_meaning_frame names levels _ _ State Frame) as Preserve.
  destruct (front_decoded_put Syntax.Name (FrontNameMeaning (heap state)) (FrontNameMeaning (heap final))
    p fuel name 64 (W 70) (MemoSchema 72 (W 64)) findName putName state i h value returned final handles values
    PutFunction Find Put ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    ltac:(discriminate) ltac:(discriminate) Table Decoded Preserve (Preserve h value Meaning) Fits Run)
    as [Returned [Locals [Updated Meanings]]].
  split;[exact Returned|split;[exact Locals|split;[exact (front_id_shared_state names levels _ _ Frame State)|]]].
  split;assumption.
Qed.
Print Assumptions front_name_table_put.
Print Assumptions front_name_table_get.
End AguaLFrontNameTable.
