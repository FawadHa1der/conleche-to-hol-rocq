(** Word-ID specialization of the upstream dense-plus-sparse TblR relation.
    It retains the exact capacity, prefix and bounded-handle obligations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindCode AguaLFrontDense AguaLFrontIdGet AguaLFrontIdSparseRelation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindCode AguaLFrontDense AguaLFrontIdGet AguaLFrontIdSparseRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTableRelation.
Record FrontTableRelation array counter schema m (table:word->option word) : Prop := FrontTable {
  table_array_size : Z.of_nat (List.length (words m (tier0 array)))<2^63;
  table_control_bound : U counter<Z.of_nat (List.length (words m (tier0 1)));
  table_prefix_bound : U (readWord m (tier0 1) counter)<=2*Z.of_nat (List.length (words m (tier0 array)));
  table_dense : forall i,U i<U (readWord m (tier0 1) counter) ->
    table i=Some (frontDenseRead m array i) /\ U (frontDenseRead m array i)<4294967296;
  table_sparse : exists sparse,FrontSparseRelation schema m sparse /\
    forall i,U (readWord m (tier0 1) counter)<=U i -> table i=sparse i
}.
Theorem front_table_get p fuel name array counter schema findName s i values final table :
  lookup p name=Some (exactFrontIdGet array counter (memoArray schema) findName) ->
  lookup p findName=Some (exactMemoFind schema) ->
  FrontTableRelation array counter schema (heap s) table ->
  invoke p (exec p fuel) name [i] s=Ok(values,final) ->
  final=s /\ exists value,table i=Some value /\ values=[value] /\ U value<4294967296.
Proof.
  intros Get Find Relation Run;destruct Relation as [Size Control Prefix Dense [sparse [Sparse Agreement]]].
  destruct (Z_lt_ge_dec (U i) (U (readWord (heap s) (tier0 1) counter))) as [Inside|Outside].
  - destruct (front_id_get_dense_invoke p fuel name array counter (memoArray schema) findName s i values final Get Inside Run) as [Values State].
    split;[exact State|exists (frontDenseRead (heap s) array i)].
    destruct (Dense i Inside) as [Bound Fits];exact (conj Bound (conj Values Fits)).
  - apply Z.ge_le in Outside;destruct (front_sparse_get_logical p fuel name array counter schema findName s i values final sparse
      Get Find Sparse Outside Run) as [State [value [Bound [Values Fits]]]].
    split;[exact State|exists value;rewrite Agreement by exact Outside;exact (conj Bound (conj Values Fits))].
Qed.
Theorem front_table_zero array counter schema m :
  Z.of_nat (List.length (words m (tier0 array)))<2^63 ->
  U counter<Z.of_nat (List.length (words m (tier0 1))) ->
  U (memoControl schema)+2<=Z.of_nat (List.length (words m (tier0 1))) ->
  (forall i,readWord m (tier0 1) i=W 0) ->
  (forall i,readWord m (tier0 (memoArray schema)) i=W 0) ->
  FrontTableRelation array counter schema m (fun _=>None).
Proof.
  intros Size Control Room Ctl Empty;constructor;try assumption.
  - rewrite Ctl;change (U (W 0)) with 0;lia.
  - intros i Inside;rewrite Ctl in Inside;change (U (W 0)) with 0 in Inside;pose proof (U_range i);lia.
  - exists (fun _=>None);split;[apply memo_relation_zero;assumption|reflexivity].
Qed.
Print Assumptions front_table_get.
Print Assumptions front_table_zero.
End AguaLFrontTableRelation.
