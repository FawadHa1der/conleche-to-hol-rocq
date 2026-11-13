(** The actual fresh put after a modeled miss establishes the extended
    sparse ID map, including every prior value and collision path. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindFunction AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLArenaMemoPutFresh
  AguaLFrontIdSparseRelation AguaLFrontTableOverwrite AguaLFrontSparseInsert.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindFunction AguaLArenaMemoPutCode AguaLArenaMemoPutState AguaLArenaMemoPutFresh
  AguaLFrontIdSparseRelation AguaLFrontTableOverwrite AguaLFrontSparseInsert.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSparsePutMiss.
Theorem front_sparse_put_miss p fuel name schema grow s key value slot steps values final sparse :
  lookup p name=Some (exactMemoPut schema grow) -> memoArray schema<>1%nat ->
  FrontSparseRelation schema (heap s) sparse -> key<>tombstone -> U value<4294967296 ->
  memoGrowNeeded schema (heap s)=false -> memoFindModel schema (heap s) key (W 0)=[W 0;slot;steps] ->
  invoke p (exec p fuel) name [key;W 0;value;W 0;slot] s=Ok(values,final) ->
  values=[W 0] /\ locals final=locals s /\ FrontSparseRelation schema (heap final) (bindFront sparse key value).
Proof.
  intros Lookup Ctl Relation Allowed Fits NoGrow Miss Run.
  destruct (memo_put_fresh_invoke p fuel name schema grow s key (W 0) value slot values final Lookup NoGrow Run)
    as [Values [Locals Memory]].
  split;[exact Values|split;[exact Locals|rewrite Memory;eapply front_sparse_insert;try eassumption]].
Qed.
Print Assumptions front_sparse_put_miss.
End AguaLFrontSparsePutMiss.
