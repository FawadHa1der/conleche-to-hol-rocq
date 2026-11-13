(** Full string-name cons-table relation: actual record prefix, raw pool
    component and stored FNV fingerprint, with collision-safe physical matching. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppendContracts AguaLArenaPooledRecordFrame
  AguaLArenaFingerprintGrowth AguaLArenaNameGraphAppend AguaLArenaNamePhysical AguaLArenaNamePoolBytes
  AguaLArenaNameStringHash AguaLArenaNameStringRecord AguaLArenaNameStringMatch.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaStoreMiss AguaLArenaAppendContracts AguaLArenaPooledRecordFrame
  AguaLArenaFingerprintGrowth AguaLArenaNameGraphAppend AguaLArenaNamePhysical AguaLArenaNamePoolBytes
  AguaLArenaNameStringHash AguaLArenaNameStringRecord AguaLArenaNameStringMatch.
Unset Implicit Arguments.
Module AguaLArenaNameStringRelation.
Definition nameStringStoredHash m t i := field (constructorSchema CStr) m t i (W 3).
Definition NameStringTier m t tb := TierRelation (word*list nat) word NameKind (constructorSchema CStr)
  nameStrEq NameStringConsRecord nameStringStoredHash (fun m t i q=>q=nameStringStoredHash m t i) m t tb.
Definition NameStringStore m on persistent scratch := FingerprintStore (word*list nat) word NameKind (constructorSchema CStr)
  nameStrEq NameStringConsRecord nameStringStoredHash m on persistent scratch.
Definition nameStringProbe m t pre o l :=
  let h:=nameStringHash pre (namePoolBytes m o l) in
  storeProbe (constructorSchema CStr) m t (fun i=>nameStringMatchValue m t i pre o l h) false h h.
Local Opaque U W.
Theorem name_string_record_frame : RecordFrame (word*list nat) (constructorSchema CStr) NameStringConsRecord nameStringStoredHash.
Proof.
  intros m mf t i Outside Fields; destruct (pool_outside (constructorSchema CStr) m mf ltac:(discriminate) ltac:(discriminate) Outside) as [Low High].
  unfold NameStringConsRecord,NameStringRecord,nameStringStoredHash.
  rewrite !(Fields (W 0) eq_refl),!(Fields (W 1) eq_refl),!(Fields (W 2) eq_refl),!(Fields (W 3) eq_refl).
  rewrite (name_pool_bytes_frame m mf _ _ Low High); auto.
Qed.
Theorem name_string_match m t pre o l : RecordMatch (word*list nat) NameStringConsRecord
  (fun i=>nameStringMatchValue m t i pre o l (nameStringHash pre (namePoolBytes m o l))) m t (pre,namePoolBytes m o l).
Proof. intros i key R; exact (name_string_record_match m t i pre o l key R). Qed.
Theorem name_string_match_hash m t i pre o l h : nameStringMatchValue m t i pre o l h=true -> nameStringStoredHash m t i=h.
Proof. unfold nameStringMatchValue,nameStringStoredHash; rewrite !andb_true_iff,!eqb_spec; tauto. Qed.
Theorem name_string_query m t pre o l h : QueryKey (fun m t i key=>key=nameStringStoredHash m t i)
  (fun i=>nameStringMatchValue m t i pre o l h) m t false h.
Proof.
  intros i key Key; split; [intro Hit; rewrite Key; exact (name_string_match_hash m t i pre o l h Hit)|discriminate].
Qed.
Theorem name_string_probe_hit m t tb pre o l i j d : NameStringTier m t tb -> TierLayout (constructorSchema CStr) m t ->
  nameStringProbe m t pre o l=[W 1;i;j;d] ->
  find nameStrEq tb (pre,namePoolBytes m o l)=Some (decode (makeHandle (constructorSchema CStr) t i)).
Proof.
  intros Rel Layout Hit; eapply store_probe_hit;
    [exact Rel|exact Layout|apply name_string_match|apply name_string_query|exact Hit].
Qed.
Theorem name_string_probe_miss m t tb pre o l j d : NameStringTier m t tb -> TierLayout (constructorSchema CStr) m t ->
  nameStringProbe m t pre o l=[W 0;W 0;j;d] -> find nameStrEq tb (pre,namePoolBytes m o l)=None.
Proof.
  intros Rel Layout Miss; eapply store_probe_miss;
    [exact Rel|exact Layout|apply name_string_match|apply name_string_query|intros i Match; exact (name_string_match_hash m t i pre o l (nameStringHash pre (namePoolBytes m o l)) Match)|exact Miss].
Qed.
Print Assumptions name_string_record_frame.
Print Assumptions name_string_probe_hit.
Print Assumptions name_string_probe_miss.
End AguaLArenaNameStringRelation.
