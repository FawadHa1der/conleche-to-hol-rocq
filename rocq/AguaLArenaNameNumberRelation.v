(** Numeric-name slots contain an FNV fingerprint, not a packed exact key.
    Both fields retain their full word width; collisions are resolved by
    the actual two record comparisons. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppendContracts
  AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash
  AguaLArenaFingerprintGrowth AguaLArenaNamePhysical.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppendContracts
  AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaGrowHash
  AguaLArenaFingerprintGrowth AguaLArenaNamePhysical.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameNumberRelation.
Definition nameNumberHash m t i := fnvPair (field (constructorSchema CNum) m t i (W 0))
  (field (constructorSchema CNum) m t i (W 1)).
Definition nameNumberMatch m t pre num i := eqb (field (constructorSchema CNum) m t i (W 0)) pre &&
  eqb (field (constructorSchema CNum) m t i (W 1)) num.
Definition NameNumberTier m t tb := TierRelation (word*word) word NameKind (constructorSchema CNum)
  pairEq NameNumberRecord nameNumberHash (fun m t i key=>key=nameNumberHash m t i) m t tb.
Definition NameNumberStore m on persistent scratch :=
  FingerprintStore (word*word) word NameKind (constructorSchema CNum) pairEq NameNumberRecord nameNumberHash m on persistent scratch.
Definition nameNumberProbe m t pre num := storeProbe (constructorSchema CNum) m t (nameNumberMatch m t pre num)
  false (fnvPair pre num) (fnvPair pre num).
Local Opaque U W.
Theorem name_number_record_frame : RecordFrame (word*word) (constructorSchema CNum) NameNumberRecord nameNumberHash.
Proof.
  intros m mf t i Outside Fields; unfold NameNumberRecord,nameNumberHash.
  rewrite !(Fields (W 0) eq_refl),!(Fields (W 1) eq_refl); auto.
Qed.
Theorem name_number_match m t pre num : RecordMatch (word*word) NameNumberRecord (nameNumberMatch m t pre num) m t (pre,num).
Proof.
  intros i [a b] [Low High]; unfold nameNumberMatch; cbn [fst snd] in Low,High.
  rewrite Low,High,andb_true_iff,!eqb_spec; split; [intros [-> ->]; reflexivity|intro E; inversion E; auto].
Qed.
Theorem name_number_hash m t pre num i : nameNumberMatch m t pre num i=true -> nameNumberHash m t i=fnvPair pre num.
Proof.
  unfold nameNumberMatch,nameNumberHash; rewrite andb_true_iff,!eqb_spec; intros [-> ->]; reflexivity.
Qed.
Theorem name_number_query m t pre num : QueryKey (fun m t i key=>key=nameNumberHash m t i)
  (nameNumberMatch m t pre num) m t false (fnvPair pre num).
Proof.
  intros i key Key; split; [intro Hit; rewrite Key; apply name_number_hash; exact Hit|discriminate].
Qed.
Theorem name_number_probe_hit m t tb pre num i j d : NameNumberTier m t tb -> TierLayout (constructorSchema CNum) m t ->
  nameNumberProbe m t pre num=[W 1;i;j;d] ->
  find pairEq tb (pre,num)=Some (decode (makeHandle (constructorSchema CNum) t i)).
Proof.
  intros Rel Layout Hit; eapply store_probe_hit;
    [exact Rel|exact Layout|apply name_number_match|apply name_number_query|exact Hit].
Qed.
Theorem name_number_probe_miss m t tb pre num j d : NameNumberTier m t tb -> TierLayout (constructorSchema CNum) m t ->
  nameNumberProbe m t pre num=[W 0;W 0;j;d] -> find pairEq tb (pre,num)=None.
Proof.
  intros Rel Layout Miss; eapply store_probe_miss;
    [exact Rel|exact Layout|apply name_number_match|apply name_number_query|apply name_number_hash|exact Miss].
Qed.
Print Assumptions name_number_probe_hit.
Print Assumptions name_number_probe_miss.
End AguaLArenaNameNumberRelation.
