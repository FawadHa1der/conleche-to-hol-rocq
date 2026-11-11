(** Actual successful probe words carry the live index bound used by the
    recursive interpretation; no bound is assumed of a decoded-only result. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaGrowHash AguaLArenaKeyedProbe
  AguaLArenaStoreProbe AguaLArenaProbeIndexBounds AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaSuccHitView.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaWordFind AguaLArenaGrowHash AguaLArenaKeyedProbe
  AguaLArenaStoreProbe AguaLArenaProbeIndexBounds AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaSuccHitView.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSuccProbeDenotation.
Local Opaque U W.
Theorem succ_probe_denotes N names graph m t i key child j d : U t<2 ->
  WordTier word LevelKind (constructorSchema CSucc) fnvWord m t (succRows (levelRowsAt graph (U t))) ->
  TierLayout (constructorSchema CSucc) m t ->
  keyedProbe 7 m t (fnvWord key) key=[W 1;i;j;d] ->
  find eqb (succRows (levelRowsAt graph (U t))) key=Some (decode (makeHandle (constructorSchema CSucc) t i)) ->
  ((U t =? 0) || levelScratchOpen graph)=true -> LevelDenotes N names graph key child ->
  LevelDenotes N names graph (makeHandle (constructorSchema CSucc) t i) (TreeSucc child).
Proof.
  intros T Rel Layout Probe Found Open Child.
  change (storeProbe (constructorSchema CSucc) m t (fun _=>true) true key (fnvWord key)=[W 1;i;j;d]) in Probe.
  assert (Index:U i<nodeCapacity (constructorSchema CSucc)).
  { eapply (proj2 (store_probe_hit_index_bounds word word LevelKind (constructorSchema CSucc) eqb
      (fun m t i key=>field (constructorSchema CSucc) m t i (W 0)=key)
      (fun m t i=>fnvWord (field (constructorSchema CSucc) m t i (W 0)))
      (fun m t i key=>key=field (constructorSchema CSucc) m t i (W 0)) m t
      (succRows (levelRowsAt graph (U t))) (fun _=>true) true key (fnvWord key) i j d Rel Layout Probe)). }
  exact (succ_hit_denotes N names graph m t i key child T Index Rel Found Open Child).
Qed.
Print Assumptions succ_probe_denotes.
End AguaLArenaSuccProbeDenotation.
