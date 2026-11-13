(** A successful actual duplicate-ID check proves absence from the full
    logical table; every previously bound word ID is rejected by this check. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaMemoLogicalMiss
  AguaLFrontIdSparseRelation AguaLFrontIdFresh AguaLFrontTableRelation.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoFindCode AguaLArenaMemoLogicalMiss
  AguaLFrontIdSparseRelation AguaLFrontIdFresh AguaLFrontTableRelation.
Unset Implicit Arguments.
Module AguaLFrontTableFresh.
Theorem front_table_fresh p fuel name array counter schema findName s i values final table :
  lookup p name=Some (exactFrontIdFresh counter findName) -> lookup p findName=Some (exactMemoFind schema) ->
  FrontTableRelation array counter schema (heap s) table ->
  invoke p (exec p fuel) name [i] s=Ok(values,final) -> values=[W 0] /\ final=s /\ table i=None.
Proof.
  intros Fresh Find Relation Run.
  destruct (front_id_fresh_invoke p fuel name counter schema findName s i values final Fresh Find Run)
    as [Values [State [Outside [Allowed [slot [steps Miss]]]]]].
  split;[exact Values|split;[exact State|]].
  destruct (table_sparse array counter schema (heap s) table Relation) as [sparse [Sparse Agreement]].
  rewrite Agreement by exact Outside;exact (memo_model_miss word word schema frontIdCodec FrontHandleValue (heap s) sparse i (W 0)
    slot steps Sparse (conj Allowed eq_refl) Miss).
Qed.
Theorem front_table_rebound_rejected p fuel name array counter schema findName s i old values final table :
  lookup p name=Some (exactFrontIdFresh counter findName) -> lookup p findName=Some (exactMemoFind schema) ->
  FrontTableRelation array counter schema (heap s) table -> table i=Some old ->
  invoke p (exec p fuel) name [i] s<>Ok(values,final).
Proof.
  intros Fresh Find Relation Bound Run;destruct (front_table_fresh p fuel name array counter schema findName s i values final table
    Fresh Find Relation Run) as [_ [_ Absent]];congruence.
Qed.
Print Assumptions front_table_rebound_rejected.
End AguaLFrontTableFresh.
