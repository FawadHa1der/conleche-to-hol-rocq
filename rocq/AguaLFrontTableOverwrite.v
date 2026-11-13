(** Complete logical table preservation by the actual dense overwrite.
    The physical packed lane update is joined to the disjoint sparse map. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLHeapWrites AguaLArenaMemory AguaLArenaMemoLayout
  AguaLFrontDense AguaLFrontIdPut AguaLFrontIdOverwrite AguaLFrontTableRelation AguaLFrontTableWriteFrame.
Import ListNotations X64Words AguaL AguaLHeapWrites AguaLArenaMemory AguaLArenaMemoLayout
  AguaLFrontDense AguaLFrontIdPut AguaLFrontIdOverwrite AguaLFrontTableRelation AguaLFrontTableWriteFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTableOverwrite.
Definition bindFront (table:word->option word) i value j := if eqb j i then Some value else table j.
Local Opaque U W.
Theorem front_table_overwrite array counter schema m table i value :
  array<>1%nat -> memoArray schema<>array ->
  FrontTableRelation array counter schema m table ->
  U i<U (readWord m (tier0 1) counter) -> U value<4294967296 ->
  (U i/2 <? Z.of_nat (List.length (words m (tier0 array))))=true ->
  FrontTableRelation array counter schema (set32 m (tier0 array) i value) (bindFront table i value).
Proof.
  intros Ctl Array [Size Control Prefix Dense [sparse [Sparse Agreement]]] Inside Fits Half.
  assert (Counter:readWord (set32 m (tier0 array) i value) (tier0 1) counter=readWord m (tier0 1) counter)
    by (apply front_half_control;exact Ctl).
  constructor.
  - rewrite front_half_size;exact Size.
  - rewrite front_half_size;exact Control.
  - rewrite Counter,front_half_size;exact Prefix.
  - intros j Bound;rewrite Counter in Bound;unfold bindFront;destruct (eqb j i) eqn:Same.
    + apply eqb_spec in Same;subst j.
      rewrite front_dense_write_handle;[exact (conj eq_refl Fits)|exact Fits|unfold bound;rewrite half_index_unsigned;exact Half].
    + apply eqb_false in Same;rewrite front_dense_write_other by congruence;exact (Dense j Bound).
  - exists sparse;split.
    + apply front_sparse_framed with (m:=m);[apply front_half_memo_frame;assumption|exact Sparse].
    + intros j Beyond;rewrite Counter in Beyond.
      assert (Different:j<>i) by (intro Equal;rewrite Equal in Beyond;lia).
      unfold bindFront;rewrite (proj2 (eqb_false _ _) Different);apply Agreement;exact Beyond.
Qed.
Theorem front_table_overwrite_call p fuel name array counter schema findName putName state i value values final table :
  lookup p name=Some (exactFrontIdPut array counter findName putName) ->
  array<>1%nat -> memoArray schema<>array ->
  FrontTableRelation array counter schema (heap state) table ->
  U i<U (readWord (heap state) (tier0 1) counter) -> U value<4294967296 ->
  invoke p (exec p fuel) name [i;value] state=Ok(values,final) ->
  values=[W 0] /\ locals final=locals state /\
  FrontTableRelation array counter schema (heap final) (bindFront table i value).
Proof.
  intros Lookup Ctl Array Relation Inside Fits Run.
  destruct (front_id_put_overwrite_invoke p fuel name array counter findName putName state i value values final Lookup Inside Run)
    as [Values [Locals [Memory Half]]].
  split;[exact Values|split;[exact Locals|rewrite Memory;apply front_table_overwrite;assumption]].
Qed.
Print Assumptions front_table_overwrite_call.
End AguaLFrontTableOverwrite.
