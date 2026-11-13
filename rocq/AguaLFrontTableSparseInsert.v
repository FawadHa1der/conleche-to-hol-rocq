(** Fresh sparse insertion preserves the complete dense-plus-sparse table.
    Its separate count write is explicitly disjoint from the dense frontier. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindCode AguaLArenaMemoPutCode AguaLArenaMemoPutState
  AguaLArenaMemoFreshMemory AguaLArenaMemoFreshFrame AguaLFrontDense AguaLFrontIdPut
  AguaLFrontIdSparseRelation AguaLFrontIdSparsePut AguaLFrontIdSparseNew
  AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontSparseInsert.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindCode AguaLArenaMemoPutCode AguaLArenaMemoPutState
  AguaLArenaMemoFreshMemory AguaLArenaMemoFreshFrame AguaLFrontDense AguaLFrontIdPut
  AguaLFrontIdSparseRelation AguaLFrontIdSparsePut AguaLFrontIdSparseNew
  AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontSparseInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTableSparseInsert.
Local Opaque U W.
Theorem front_table_sparse_fresh array counter schema m table sparse key slot value count :
  array<>1%nat -> memoArray schema<>1%nat -> memoArray schema<>array -> add (memoControl schema) (W 1)<>counter ->
  FrontTableRelation array counter schema m table ->
  (forall j,U (readWord m (tier0 1) counter)<=U j -> table j=sparse j) ->
  FrontSparseRelation schema (memoFreshMemory schema m slot (memoStamp schema m) key (W 0) value count) (bindFront sparse key value) ->
  U (readWord m (tier0 1) counter)<=U key ->
  FrontTableRelation array counter schema (memoFreshMemory schema m slot (memoStamp schema m) key (W 0) value count) (bindFront table key value).
Proof.
  intros DenseCtl Ctl Array CounterIndex [Size Control Prefix Dense _] Agreement Sparse Outside.
  set (final:=memoFreshMemory schema m slot (memoStamp schema m) key (W 0) value count).
  assert (Counter:readWord final (tier0 1) counter=readWord m (tier0 1) counter)
    by (apply memo_fresh_control;assumption).
  assert (Cells:forall j,frontDenseRead final array j=frontDenseRead m array j).
  { intro j;unfold frontDenseRead,final,memoFreshMemory,memoFreshHead.
    repeat rewrite read_word_set64_other by (intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence).
    reflexivity. }
  constructor.
  - unfold final;rewrite memo_fresh_size;exact Size.
  - unfold final;rewrite memo_fresh_size;exact Control.
  - fold final;rewrite Counter;unfold final;rewrite memo_fresh_size;exact Prefix.
  - intros j Inside;fold final in Inside |- *;rewrite Counter in Inside;rewrite Cells.
    assert (Different:j<>key) by (intro Equal;rewrite Equal in Inside;lia).
    unfold bindFront;rewrite (proj2 (eqb_false _ _) Different);exact (Dense j Inside).
  - exists (bindFront sparse key value);split;[exact Sparse|].
    intros j Beyond;fold final in Beyond |- *;rewrite Counter in Beyond;unfold bindFront;destruct (eqb j key);[reflexivity|apply Agreement;exact Beyond].
Qed.
Theorem front_table_sparse_insert_call p fuel name array counter schema findName putName grow state i value values final table :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema grow) ->
  array<>1%nat -> memoArray schema<>1%nat -> memoArray schema<>array -> add (memoControl schema) (W 1)<>counter ->
  FrontTableRelation array counter schema (heap state) table -> FrontSparsePath (heap state) array counter i ->
  table i=None -> U value<4294967296 -> memoGrowNeeded schema (heap state)=false ->
  invoke p (exec p fuel) name [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontTableRelation array counter schema (heap final) (bindFront table i value).
Proof.
  intros Lookup Find Put DenseCtl Ctl Array CounterIndex Relation Path Absent Fits NoGrow Run.
  destruct (table_sparse array counter schema (heap state) table Relation) as [sparse [Sparse Agreement]].
  assert (Missing:sparse i=None) by (rewrite <-Agreement;[exact Absent|exact (proj1 Path)]).
  destruct (front_id_put_sparse_new_invoke p fuel name array counter schema findName putName grow state i value values final
    sparse Lookup Find Put Path Sparse Missing NoGrow Run) as [Values [Locals [Allowed [slot [steps [Miss Memory]]]]]].
  split;[exact Values|split;[exact Locals|rewrite Memory]].
  eapply front_table_sparse_fresh;[exact DenseCtl|exact Ctl|exact Array|exact CounterIndex|exact Relation|exact Agreement| |exact (proj1 Path)].
  eapply front_sparse_insert;try eassumption.
Qed.
Print Assumptions front_table_sparse_insert_call.
End AguaLFrontTableSparseInsert.
