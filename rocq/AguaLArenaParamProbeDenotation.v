(** Actual successful probe words carry the live index bound used by the
    recursive interpretation; no bound is assumed of a decoded-only result. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaGrowHash AguaLArenaKeyedProbe
  AguaLArenaStoreProbe AguaLArenaProbeIndexBounds AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaParamHitView.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaGrowHash AguaLArenaKeyedProbe
  AguaLArenaStoreProbe AguaLArenaProbeIndexBounds AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaParamHitView.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaParamProbeDenotation.
Local Opaque U W.
Theorem param_probe_denotes N names graph m t i key name j d : U t<2 ->
  WordTier word LevelKind (constructorSchema CParam) fnvWord m t (paramRows (levelRowsAt graph (U t))) ->
  TierLayout (constructorSchema CParam) m t ->
  keyedProbe 15 m t (fnvWord key) key=[W 1;i;j;d] ->
  find eqb (paramRows (levelRowsAt graph (U t))) key=Some (decode (makeHandle (constructorSchema CParam) t i)) ->
  ((U t =? 0) || levelScratchOpen graph)=true -> names key=Some name ->
  LevelDenotes N names graph (makeHandle (constructorSchema CParam) t i) (TreeParam name).
Proof.
  intros T Rel Layout Probe Found Open Name.
  change (storeProbe (constructorSchema CParam) m t (fun _=>true) true key (fnvWord key)=[W 1;i;j;d]) in Probe.
  assert (Index:U i<nodeCapacity (constructorSchema CParam)).
  { eapply (proj2 (store_probe_hit_index_bounds word word LevelKind (constructorSchema CParam) eqb
      (fun m t i key=>field (constructorSchema CParam) m t i (W 0)=key)
      (fun m t i=>fnvWord (field (constructorSchema CParam) m t i (W 0)))
      (fun m t i key=>key=field (constructorSchema CParam) m t i (W 0)) m t
      (paramRows (levelRowsAt graph (U t))) (fun _=>true) true key (fnvWord key) i j d Rel Layout Probe)). }
  exact (param_hit_denotes N names graph m t i key name T Index Rel Found Open Name).
Qed.
Print Assumptions param_probe_denotes.
End AguaLArenaParamProbeDenotation.
