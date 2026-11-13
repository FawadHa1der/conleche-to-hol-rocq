(** Complete actual table put, including new sparse keys whenever that path
    does not request growth. The growth premise applies only to new sparse
    insertion; all dense and existing-binding paths remain unrestricted. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoFindCode AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLFrontIdPut AguaLFrontIdSparsePut
  AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontTableAppend AguaLFrontTableUpdate AguaLFrontTableSparseInsert.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoFindCode AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLFrontIdPut AguaLFrontIdSparsePut
  AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontTableAppend AguaLFrontTableUpdate AguaLFrontTableSparseInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTablePut.
Local Opaque U W.
Theorem front_table_put_call p fuel name array counter schema findName putName grow state i value values final table :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema grow) ->
  array<>1%nat -> memoArray schema<>array -> memoArray schema<>1%nat ->
  memoControl schema<>counter -> add (memoControl schema) (W 1)<>counter ->
  FrontTableRelation array counter schema (heap state) table -> U value<4294967296 ->
  (FrontSparsePath (heap state) array counter i -> table i=None -> memoGrowNeeded schema (heap state)=false) ->
  invoke p (exec p fuel) name [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontTableRelation array counter schema (heap final) (bindFront table i value).
Proof.
  intros Lookup Find Put Ctl Array Memo Control CountIndex Relation Fits NoGrow Run.
  destruct (table i) as [prior|] eqn:Present.
  - exact (front_table_update_call p fuel name array counter schema findName putName grow state i value values final table prior
      Lookup Find Put Ctl Array Memo Control Relation Present Fits Run).
  - assert (Outside:U (readWord (heap state) (tier0 1) counter)<=U i).
    { destruct (Z_lt_ge_dec (U i) (U (readWord (heap state) (tier0 1) counter))) as [Inside|Beyond];[|apply Z.ge_le;exact Beyond].
      destruct (table_dense array counter schema (heap state) table Relation i Inside) as [Found Read];rewrite Present in Found;discriminate. }
    assert (Sparse:FrontSparsePath (heap state) array counter i ->
      values=[W 0] /\ locals final=locals state /\
      FrontTableRelation array counter schema (heap final) (bindFront table i value)).
    { intro Path;exact (front_table_sparse_insert_call p fuel name array counter schema findName putName grow
        state i value values final table Lookup Find Put Ctl Memo Array CountIndex Relation Path Present Fits (NoGrow Path eq_refl) Run). }
    destruct (eqb i (readWord (heap state) (tier0 1) counter)) eqn:Frontier.
    + apply eqb_spec in Frontier.
      destruct (Z_lt_ge_dec (U (evalBin BShr i (W 1))) (U (len64 (heap state) (tier0 array)))) as [Room|Full].
      * exact (front_table_append_call p fuel name array counter schema findName putName state i value values final table
          Lookup Ctl Array Memo Control Relation Frontier Room Fits Run).
      * apply Sparse;split;[exact Outside|right;apply Z.ge_le;exact Full].
    + apply Sparse;split;[exact Outside|left;apply eqb_false;exact Frontier].
Qed.
Print Assumptions front_table_put_call.
End AguaLFrontTablePut.
