(** Every successful actual update of an already bound machine-word ID
    preserves the complete table. Dispatch is proved over all three real
    branches: dense overwrite, dense append, and sparse overwrite. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoFindCode AguaLArenaMemoPutCode AguaLFrontIdPut AguaLFrontIdSparsePut
  AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontTableAppend AguaLFrontTableSparseOverwrite.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoFindCode AguaLArenaMemoPutCode AguaLFrontIdPut AguaLFrontIdSparsePut
  AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontTableAppend AguaLFrontTableSparseOverwrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTableUpdate.
Local Opaque U W.
Theorem front_table_update_call p fuel name array counter schema findName putName grow state i value values final table prior :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema grow) ->
  array<>1%nat -> memoArray schema<>array -> memoArray schema<>1%nat -> memoControl schema<>counter ->
  FrontTableRelation array counter schema (heap state) table -> table i=Some prior -> U value<4294967296 ->
  invoke p (exec p fuel) name [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontTableRelation array counter schema (heap final) (bindFront table i value).
Proof.
  intros Lookup Find Put Ctl Array Memo Control Relation Present Fits Run.
  destruct (Z_lt_ge_dec (U i) (U (readWord (heap state) (tier0 1) counter))) as [Inside|Outside].
  - exact (front_table_overwrite_call p fuel name array counter schema findName putName state i value values final table
      Lookup Ctl Array Relation Inside Fits Run).
  - apply Z.ge_le in Outside.
    assert (Sparse:FrontSparsePath (heap state) array counter i ->
      values=[W 0] /\ locals final=locals state /\
      FrontTableRelation array counter schema (heap final) (bindFront table i value)).
    { intro Path;exact (front_table_sparse_overwrite_call p fuel name array counter schema findName putName grow
        state i value values final table prior Lookup Find Put Memo Array Relation Path Present Fits Run). }
    destruct (eqb i (readWord (heap state) (tier0 1) counter)) eqn:Frontier.
    + apply eqb_spec in Frontier.
      destruct (Z_lt_ge_dec (U (evalBin BShr i (W 1))) (U (len64 (heap state) (tier0 array)))) as [Room|Full].
      * exact (front_table_append_call p fuel name array counter schema findName putName state i value values final table
          Lookup Ctl Array Memo Control Relation Frontier Room Fits Run).
      * apply Sparse;split;[exact Outside|right;apply Z.ge_le;exact Full].
    + apply Sparse;split;[exact Outside|left;apply eqb_false;exact Frontier].
Qed.
Print Assumptions front_table_update_call.
End AguaLFrontTableUpdate.
