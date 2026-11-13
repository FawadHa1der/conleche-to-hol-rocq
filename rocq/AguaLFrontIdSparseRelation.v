(** The parser sparse-ID codec and logical handle reading. IDs are the full
    word key with second key zero; successful values are genuine 32-bit handles. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindCode AguaLArenaMemoLogicalHit AguaLFrontIdGet AguaLFrontIdSparseGet.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoFindCode AguaLArenaMemoLogicalHit AguaLFrontIdGet AguaLFrontIdSparseGet.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontIdSparseRelation.
Definition frontIdCodec : memoCodec word.
Proof.
  refine (MemoCodec word (fun k1 _=>k1) (fun k=>(k,W 0)) (fun k1 k2=>k1<>tombstone /\ k2=W 0) _ _).
  - intros a b [Allowed Zero];subst b;reflexivity.
  - intros a b [Allowed _];exact Allowed.
Defined.
Definition FrontHandleValue (_:mem) (stored value:word) := stored=value /\ U value<4294967296.
Definition FrontSparseRelation schema m f := MemoRelation word word schema frontIdCodec FrontHandleValue m f.
Theorem front_sparse_get_logical p fuel name array counter schema findName s i values final f :
  lookup p name=Some (exactFrontIdGet array counter (memoArray schema) findName) ->
  lookup p findName=Some (exactMemoFind schema) ->
  FrontSparseRelation schema (heap s) f ->
  U (readWord (heap s) (tier0 1) counter)<=U i ->
  invoke p (exec p fuel) name [i] s=Ok(values,final) ->
  final=s /\ exists value,f i=Some value /\ values=[value] /\ U value<4294967296.
Proof.
  intros Get Find Relation Outside Run.
  destruct (front_id_get_sparse_invoke p fuel name array counter schema findName s i values final Get Find Outside Run)
    as [State [Allowed [slot [steps [Hit Values]]]]].
  split;[exact State|].
  destruct (memo_model_hit word word schema frontIdCodec FrontHandleValue (heap s) f i (W 0) slot steps Relation Allowed Hit)
    as [value [Bound [Read Fits]]].
  exists value;split;[exact Bound|split;[rewrite Read in Values;exact Values|exact Fits]].
Qed.
Print Assumptions front_sparse_get_logical.
End AguaLFrontIdSparseRelation.
