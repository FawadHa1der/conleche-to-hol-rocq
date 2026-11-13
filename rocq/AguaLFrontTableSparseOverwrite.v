(** Complete dense-plus-sparse table preservation for an actual overwrite of
    an already bound sparse ID. Dense cells and the frontier are unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindCode AguaLArenaMemoPutCode AguaLArenaMemoHitSlot AguaLArenaMemoValueWrite
  AguaLFrontDense AguaLFrontIdPut AguaLFrontIdSparseRelation AguaLFrontIdSparsePut
  AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontSparseOverwrite.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindCode AguaLArenaMemoPutCode AguaLArenaMemoHitSlot AguaLArenaMemoValueWrite
  AguaLFrontDense AguaLFrontIdPut AguaLFrontIdSparseRelation AguaLFrontIdSparsePut
  AguaLFrontTableRelation AguaLFrontTableOverwrite AguaLFrontSparseOverwrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTableSparseOverwrite.
Local Opaque U W.
Theorem front_table_sparse_value array counter schema m table sparse key slot value :
  memoArray schema<>1%nat -> memoArray schema<>array ->
  FrontTableRelation array counter schema m table ->
  (forall j,U (readWord m (tier0 1) counter)<=U j -> table j=sparse j) ->
  FrontSparseRelation schema (memoSetValue schema m slot value) (bindFront sparse key value) ->
  U (readWord m (tier0 1) counter)<=U key ->
  FrontTableRelation array counter schema (memoSetValue schema m slot value) (bindFront table key value).
Proof.
  intros Ctl Array [Size Control Prefix Dense _] Agreement Sparse Outside.
  assert (Counter:readWord (memoSetValue schema m slot value) (tier0 1) counter=readWord m (tier0 1) counter)
    by (apply memo_value_write_control;exact Ctl).
  assert (Cells:forall j,frontDenseRead (memoSetValue schema m slot value) array j=frontDenseRead m array j).
  { intro j;unfold frontDenseRead,memoSetValue;rewrite read_word_set64_other;[reflexivity|].
    intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence. }
  constructor.
  - rewrite memo_value_write_size;exact Size.
  - rewrite memo_value_write_size;exact Control.
  - rewrite Counter,memo_value_write_size;exact Prefix.
  - intros j Inside;rewrite Counter in Inside;rewrite Cells.
    assert (Different:j<>key) by (intro Equal;rewrite Equal in Inside;lia).
    unfold bindFront;rewrite (proj2 (eqb_false _ _) Different);exact (Dense j Inside).
  - exists (bindFront sparse key value);split;[exact Sparse|].
    intros j Beyond;rewrite Counter in Beyond;unfold bindFront;destruct (eqb j key);[reflexivity|apply Agreement;exact Beyond].
Qed.
Theorem front_table_sparse_overwrite_call p fuel name array counter schema findName putName grow state i value values final table prior :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  lookup p findName=Some (exactMemoFind schema) -> lookup p putName=Some (exactMemoPut schema grow) ->
  memoArray schema<>1%nat -> memoArray schema<>array ->
  FrontTableRelation array counter schema (heap state) table -> FrontSparsePath (heap state) array counter i ->
  table i=Some prior -> U value<4294967296 ->
  invoke p (exec p fuel) name [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontTableRelation array counter schema (heap final) (bindFront table i value).
Proof.
  intros Lookup Find Put Ctl Array Relation Path Present Fits Run.
  destruct (table_sparse array counter schema (heap state) table Relation) as [sparse [Sparse Agreement]].
  assert (Bound:sparse i=Some prior) by (rewrite <-Agreement;[exact Present|exact (proj1 Path)]).
  destruct (front_id_put_sparse_invoke p fuel name array counter schema findName putName grow state i value values final
    sparse prior Lookup Find Put Path Sparse Bound Run) as [Values [Locals [Allowed [slot [steps [Hit [Memory Store]]]]]]].
  split;[exact Values|split;[exact Locals|rewrite Memory]].
  eapply front_table_sparse_value;[exact Ctl|exact Array|exact Relation|exact Agreement| |exact (proj1 Path)].
  destruct Sparse as [Room [Epoch [Region Rest]]].
  destruct (memo_model_hit_slot schema (heap state) i (W 0) slot steps Region Hit) as [Inside [Live [Key1 Key2]]].
  apply front_sparse_overwrite;try assumption;exact (conj Room (conj Epoch (conj Region Rest))).
Qed.
Print Assumptions front_table_sparse_overwrite_call.
End AguaLFrontTableSparseOverwrite.
