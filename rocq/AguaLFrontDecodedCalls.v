(** Successful actual ID operations on source tables whose handles carry a
    value relation. Physical arena decoders instantiate this relation separately. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdFresh
  AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontSourcePutGeneral AguaLFrontDecodedIds.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontIdGet AguaLFrontIdPut AguaLFrontIdFresh
  AguaLFrontNatIds AguaLFrontSourceIds AguaLFrontSourcePutGeneral AguaLFrontDecodedIds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecodedCalls.
Theorem front_decoded_get A (decode:word->A->Prop) p fuel name array counter schema findName
    state i returned final handles values :
  lookup p name=Some (exactFrontIdGet array counter (memoArray schema) findName) ->
  lookup p findName=Some (exactMemoFind schema) ->
  FrontSourceTable array counter schema (heap state) handles -> DecodedIdTable decode handles values ->
  invoke p (exec p fuel) name [i] state=Ok(returned,final) ->
  final=state /\ exists h value,returned=[h] /\ U h<4294967296 /\
    table_get values (wordId i)=Some value /\ decode h value.
Proof.
  intros Get Find Table Decoded Run.
  destruct (front_source_get p fuel name array counter schema findName state i returned final handles Get Find Table Run)
    as [State [h [Read [Returned Bound]]]].
  destruct (decoded_ids_get A decode handles values Decoded (wordId i) h Read) as [value [Value Meaning]].
  split;[exact State|exists h,value;repeat split;assumption].
Qed.
Theorem front_decoded_fresh A (decode:word->A->Prop) p fuel name array counter schema findName
    state i returned final handles values :
  lookup p name=Some (exactFrontIdFresh counter findName) ->
  lookup p findName=Some (exactMemoFind schema) ->
  FrontSourceTable array counter schema (heap state) handles -> DecodedIdTable decode handles values ->
  invoke p (exec p fuel) name [i] state=Ok(returned,final) ->
  returned=[W 0] /\ final=state /\ table_bound values (wordId i)=false.
Proof.
  intros Fresh Find Table Decoded Run.
  destruct (front_source_fresh p fuel name array counter schema findName state i returned final handles Fresh Find Table Run)
    as [Returned [State Missing]].
  rewrite (decoded_ids_bound A decode handles values Decoded) in Missing.
  repeat split;assumption.
Qed.
Theorem front_decoded_put A (decode after:word->A->Prop) p fuel name array counter schema findName putName
    state i h value returned final handles values :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  lookup p findName=Some (exactMemoFind schema) ->
  lookup p putName=Some (exactMemoPut schema (memoGrowBlock schema)) ->
  array<>1%nat -> memoArray schema<>array -> memoArray schema<>1%nat ->
  memoControl schema<>counter -> add (memoControl schema) (W 1)<>counter ->
  FrontSourceTable array counter schema (heap state) handles -> DecodedIdTable decode handles values ->
  (forall old v,decode old v -> after old v) -> after h value -> U h<4294967296 ->
  invoke p (exec p fuel) name [i;h] state=Ok(returned,final) ->
  returned=[W 0] /\ locals final=locals state /\
  FrontSourceTable array counter schema (heap final) ((wordId i,h)::handles) /\
  DecodedIdTable after ((wordId i,h)::handles) ((wordId i,value)::values).
Proof.
  intros PutFunction Find Put Ctl Array Memo Control Count Table Decoded Preserve Meaning Fits Run.
  destruct (front_source_put_general p fuel name array counter schema findName putName state i h returned final handles
    PutFunction Find Put Ctl Array Memo Control Count Table Fits Run) as [Returned [Locals Updated]].
  split;[exact Returned|split;[exact Locals|split;[exact Updated|]]].
  apply decoded_ids_cons;[exact Meaning|eapply decoded_ids_preserve;[exact Preserve|exact Decoded]].
Qed.
Print Assumptions front_decoded_put.
Print Assumptions front_decoded_get.
End AguaLFrontDecodedCalls.
