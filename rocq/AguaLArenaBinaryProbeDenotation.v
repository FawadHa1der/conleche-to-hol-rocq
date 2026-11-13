(** Real binary-table probe hits supply the raw live index used by the
    recursive interpretation; truncating decode is never a bound premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey
  AguaLArenaGrowHash AguaLArenaKeyedProbe AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
  AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaBinaryLevelObservation
  AguaLArenaBinaryFreshDenotation AguaLArenaBinaryHitView.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPackKey
  AguaLArenaGrowHash AguaLArenaKeyedProbe AguaLArenaStoreProbe AguaLArenaProbeIndexBounds
  AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaBinaryLevelObservation AguaLArenaBinaryFreshDenotation AguaLArenaBinaryHitView.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryProbeDenotation.
Local Opaque U W.
Theorem binary_probe_denotes N names graph imax m t i a b left right j d : U t<2 ->
  BinaryTier graph imax m t -> TierLayout (constructorSchema (binaryConstructor imax)) m t ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) m t (fnvPair a b) (packKey a b)=[W 1;i;j;d] ->
  find pairEq (binaryRows (levelRowsAt graph (U t)) imax) (a,b)=
    Some (decode (makeHandle (constructorSchema (binaryConstructor imax)) t i)) ->
  ((U t =? 0) || levelScratchOpen graph)=true ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  LevelDenotes N names graph (makeHandle (constructorSchema (binaryConstructor imax)) t i) (binaryTree N imax left right).
Proof.
  intros T Rel Layout Probe Found Open A B.
  set (schema:=constructorSchema (binaryConstructor imax)) in *.
  change (storeProbe schema m t (fun _=>true) true (packKey a b) (fnvPair a b)=[W 1;i;j;d]) in Probe.
  assert (Index:U i<nodeCapacity schema).
  { exact (proj2 (store_probe_hit_index_bounds (word*word) word LevelKind schema pairEq
      (fun m t i key=>packedFieldLow schema m t i=fst key /\ packedFieldHigh schema m t i=snd key)
      (fun m t i=>fnvPair (packedFieldLow schema m t i) (packedFieldHigh schema m t i))
      (fun m t i key=>U (packedFieldLow schema m t i)<4294967296 /\ U (packedFieldHigh schema m t i)<4294967296 /\
        key=packKey (packedFieldLow schema m t i) (packedFieldHigh schema m t i)) m t
      (binaryRows (levelRowsAt graph (U t)) imax) (fun _=>true) true (packKey a b) (fnvPair a b) i j d Rel Layout Probe)). }
  exact (binary_hit_denotes N names graph imax m t i a b left right T Index Rel Found Open A B).
Qed.
Print Assumptions binary_probe_denotes.
End AguaLArenaBinaryProbeDenotation.
