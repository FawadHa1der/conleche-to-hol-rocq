(** Actual zero-table probe hits denote zero. The probe's live index bound
    prevents a truncated handle from masquerading as a valid stored row. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaNullaryFind AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
  AguaLArenaLevelGraph AguaLArenaLevelGraphView AguaLArenaLevelDenotation.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaNullaryFind AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
  AguaLArenaLevelGraph AguaLArenaLevelGraphView AguaLArenaLevelDenotation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroProbeDenotation.
Local Opaque U W.
Theorem zero_hit_denotes N names graph m t i : U t<2 -> U i<nodeCapacity (constructorSchema CZero) ->
  NullaryTier unit word LevelKind (constructorSchema CZero) m t (zeroRows (levelRowsAt graph (U t))) ->
  find (fun _ _=>true) (zeroRows (levelRowsAt graph (U t))) tt=
    Some (decode (makeHandle (constructorSchema CZero) t i)) ->
  ((U t =? 0) || levelScratchOpen graph)=true ->
  LevelDenotes N names graph (makeHandle (constructorSchema CZero) t i) TreeZero.
Proof.
  intros T I [_ [_ [_ [_ [_ [Back _]]]]]] Found Open.
  pose proof (Back tt _ Found) as Row.
  assert (Index:index (@decode LevelKind (makeHandle (constructorSchema CZero) t i))=U i).
  { exact (proj2 (proj2 (proj2 (decoded_narrow_fields LevelKind (W 0) t i eq_refl T I)))). }
  rewrite Index in Row; apply denotes_zero with (d:=W 0).
  change (levelView graph (narrowWord (W 0) t i)=Some (NodeZero,W 0)).
  rewrite level_view_narrow by assumption || reflexivity.
  change (option_map (fun _ : unit=>(NodeZero,W 0))
    (nth_error (nodes (zeroRows (levelRowsAt graph (U t)))) (Z.to_nat (U i)))=Some (NodeZero,W 0)).
  now rewrite Row.
Qed.
Theorem zero_probe_denotes N names graph m t i j d : U t<2 ->
  NullaryTier unit word LevelKind (constructorSchema CZero) m t (zeroRows (levelRowsAt graph (U t))) ->
  TierLayout (constructorSchema CZero) m t ->
  storeProbe (constructorSchema CZero) m t (fun _=>true) true (W 0) nullaryHash=[W 1;i;j;d] ->
  find (fun _ _=>true) (zeroRows (levelRowsAt graph (U t))) tt=
    Some (decode (makeHandle (constructorSchema CZero) t i)) ->
  ((U t =? 0) || levelScratchOpen graph)=true ->
  LevelDenotes N names graph (makeHandle (constructorSchema CZero) t i) TreeZero.
Proof.
  intros T Rel Layout Probe Found Open.
  assert (Index:U i<nodeCapacity (constructorSchema CZero)).
  { exact (proj2 (store_probe_hit_index_bounds unit word LevelKind (constructorSchema CZero) (fun _ _=>true)
      (fun _ _ _ _=>True) (fun _ _ _=>nullaryHash) (fun _ _ _ key=>key=W 0) m t
      (zeroRows (levelRowsAt graph (U t))) (fun _=>true) true (W 0) nullaryHash i j d Rel Layout Probe)). }
  exact (zero_hit_denotes N names graph m t i T Index Rel Found Open).
Qed.
Print Assumptions zero_probe_denotes.
End AguaLArenaZeroProbeDenotation.
