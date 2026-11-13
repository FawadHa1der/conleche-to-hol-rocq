(** A checked invocation of the actual found-key memo put preserves the
    complete sparse ID map while replacing exactly its selected binding. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindFunction AguaLArenaMemoHitSlot AguaLArenaMemoPutCode AguaLArenaMemoPutHit
  AguaLArenaMemoValueWrite AguaLFrontIdSparseRelation AguaLFrontTableOverwrite AguaLFrontSparseOverwrite.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindFunction AguaLArenaMemoHitSlot AguaLArenaMemoPutCode AguaLArenaMemoPutHit
  AguaLArenaMemoValueWrite AguaLFrontIdSparseRelation AguaLFrontTableOverwrite AguaLFrontSparseOverwrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSparsePutHit.
Theorem front_sparse_put_hit p fuel name schema grow s key value slot steps values final sparse :
  lookup p name=Some (exactMemoPut schema grow) -> memoArray schema<>1%nat ->
  FrontSparseRelation schema (heap s) sparse -> key<>tombstone -> U value<4294967296 ->
  memoFindModel schema (heap s) key (W 0)=[W 1;slot;steps] ->
  invoke p (exec p fuel) name [key;W 0;value;W 1;slot] s=Ok(values,final) ->
  values=[W 0] /\ locals final=locals s /\
  heap final=memoSetValue schema (heap s) slot value /\
  FrontSparseRelation schema (heap final) (bindFront sparse key value).
Proof.
  intros Lookup Ctl Relation Allowed Fits Hit Run.
  destruct (memo_put_hit_invoke p fuel name schema grow s key (W 0) value (W 1) slot values final
    Lookup ltac:(discriminate) Run) as [Values [Locals [Memory Bound]]].
  split;[exact Values|split;[exact Locals|split;[exact Memory|]]].
  destruct Relation as [Room [Nonzero [Region Rest]]].
  destruct (memo_model_hit_slot schema (heap s) key (W 0) slot steps Region Hit) as [Inside [Live [Key1 Key2]]].
  rewrite Memory;apply front_sparse_overwrite;try assumption.
  exact (conj Room (conj Nonzero (conj Region Rest))).
Qed.
Print Assumptions front_sparse_put_hit.
End AguaLFrontSparsePutHit.
