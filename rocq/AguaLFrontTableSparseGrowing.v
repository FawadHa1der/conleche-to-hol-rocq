(** Full dense/sparse table preservation for actual fresh sparse insertion,
    including the complete growing memo call. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontIdPut AguaLFrontIdSparsePut AguaLFrontIdSparseRelation
  AguaLFrontIdSparseGrowing AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontPrefixFrame AguaLFrontMemoGrowthFrame.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoFindCode
  AguaLArenaMemoPutCode AguaLArenaMemoGrowCode AguaLFrontIdPut AguaLFrontIdSparsePut AguaLFrontIdSparseRelation
  AguaLFrontIdSparseGrowing AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontPrefixFrame AguaLFrontMemoGrowthFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTableSparseGrowing.
Local Opaque U W.
Theorem front_table_sparse_frame array counter schema m final table sparse key value :
  FrontTableRelation array counter schema m table -> FrontPrefixFrame array counter m final ->
  (forall j,U (readWord m (tier0 1) counter)<=U j -> table j=sparse j) ->
  FrontSparseRelation schema final (bindFront sparse key value) -> U (readWord m (tier0 1) counter)<=U key ->
  FrontTableRelation array counter schema final (bindFront table key value).
Proof.
  intros [Size Control Prefix Dense _] [DenseSize [CtlSize [Counter Cells]]] Agreement Sparse Outside;constructor.
  - rewrite DenseSize;exact Size.
  - rewrite CtlSize;exact Control.
  - rewrite Counter,DenseSize;exact Prefix.
  - intros j Inside;rewrite Counter in Inside;rewrite Cells.
    assert (Different:j<>key) by (intro Equal;rewrite Equal in Inside;lia).
    unfold bindFront;rewrite (proj2 (eqb_false _ _) Different);exact (Dense j Inside).
  - exists (bindFront sparse key value);split;[exact Sparse|].
    intros j Beyond;rewrite Counter in Beyond;unfold bindFront;destruct (eqb j key);[reflexivity|apply Agreement;exact Beyond].
Qed.
Theorem front_table_sparse_growing_call p fuel name array counter schema findName putName state i value values final table :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema (memoGrowBlock schema)) ->
  array<>1%nat -> memoArray schema<>1%nat -> memoArray schema<>array -> add (memoControl schema) (W 1)<>counter ->
  FrontTableRelation array counter schema (heap state) table -> FrontSparsePath (heap state) array counter i ->
  table i=None -> U value<4294967296 -> invoke p (exec p fuel) name [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\ FrontTableRelation array counter schema (heap final) (bindFront table i value).
Proof.
  intros Lookup Find Put DenseCtl Ctl Array CounterIndex Relation Path Absent Fits Run.
  destruct (table_sparse array counter schema (heap state) table Relation) as [sparse [Sparse Agreement]].
  assert (Missing:sparse i=None) by (rewrite <-Agreement;[exact Absent|exact (proj1 Path)]).
  destruct (front_id_put_sparse_growing_invoke p fuel name array counter schema findName putName state i value values final sparse
    Lookup Find Put Ctl Path Sparse Missing Fits Run) as [Values [Locals [Result [before [slot [count [Memory Transition]]]]]]].
  assert (Frame:FrontPrefixFrame array counter (heap state) (heap final)).
  { eapply front_prefix_frame_trans with (mid:=before).
    - destruct Transition as [Same|[moved Growth]];[subst before;apply front_prefix_frame_refl|].
      eapply front_memo_growth_frame;try eassumption.
    - rewrite Memory;apply front_prefix_fresh_frame;assumption. }
  split;[exact Values|split;[exact Locals|]].
  exact (front_table_sparse_frame array counter schema (heap state) (heap final) table sparse i value Relation Frame Agreement Result (proj1 Path)).
Qed.
Print Assumptions front_table_sparse_growing_call.
End AguaLFrontTableSparseGrowing.
