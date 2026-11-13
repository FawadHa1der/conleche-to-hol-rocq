(** Exact two-word numeric-name append preserves its full fingerprint
    relation, including collision-aware lookup, both tiers and slot reachability. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom AguaLArenaAppendStore
  AguaLArenaPairFind AguaLArenaPairAppendContracts AguaLArenaGrowHash AguaLArenaFingerprintGrowth
  AguaLArenaNamePhysical AguaLArenaNameNumberRelation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom AguaLArenaAppendStore
  AguaLArenaPairFind AguaLArenaPairAppendContracts AguaLArenaGrowHash AguaLArenaFingerprintGrowth
  AguaLArenaNamePhysical AguaLArenaNameNumberRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameNumberAppend.
Local Opaque U W.
Theorem name_number_new_record m pre num : NewRecord (word*word) (constructorSchema CNum) NameNumberRecord
  nameNumberHash (fun m t i q=>q=nameNumberHash m t i) m [pre;num] (pre,num) (fnvPair pre num) (fnvPair pre num).
Proof.
  intros t j T Room Closed.
  assert (Low:field (constructorSchema CNum)
    (appendRecord (constructorSchema CNum) m t [pre;num] j (count (constructorSchema CNum) m t) (fnvPair pre num))
    t (count (constructorSchema CNum) m t) (W 0)=pre).
  { rewrite append_complete_field; [reflexivity|apply constructor_schema_wf|exact Room|reflexivity|reflexivity]. }
  assert (High:field (constructorSchema CNum)
    (appendRecord (constructorSchema CNum) m t [pre;num] j (count (constructorSchema CNum) m t) (fnvPair pre num))
    t (count (constructorSchema CNum) m t) (W 1)=num).
  { rewrite append_complete_field; [reflexivity|apply constructor_schema_wf|exact Room|reflexivity|reflexivity]. }
  unfold NameNumberRecord,nameNumberHash; rewrite Low,High; cbn [fst snd]; repeat split; reflexivity.
Qed.
Theorem name_number_append_persistent m persistent scratch pre num j d dd :
  NameNumberStore m false persistent scratch ->
  nameNumberProbe m (W 0) pre num=[W 0;W 0;j;d] -> PushRoom (constructorSchema CNum) m (W 0) ->
  NameNumberStore
    (appendRecord (constructorSchema CNum) m (W 0) [pre;num] j (count (constructorSchema CNum) m (W 0)) (fnvPair pre num)) false
    (push pairEq persistent (pre,num) dd (decode (makeHandle (constructorSchema CNum) (W 0) (count (constructorSchema CNum) m (W 0))))) scratch.
Proof.
  intros Store Probe Room; apply append_store_persistent with
    (mt:=nameNumberMatch m (W 0) pre num) (ex:=false) (qhash:=fnvPair pre num) (d:=d);
    [apply constructor_schema_wf|apply pair_eq_law|exact Store|apply name_number_record_frame|
     apply fingerprint_key_frame|apply name_number_new_record|apply name_number_match|apply name_number_query|
     apply name_number_hash|exact Probe|exact Room|reflexivity].
Qed.
Theorem name_number_append_scratch m on persistent scratch pre num j d dd :
  NameNumberStore m on persistent scratch ->
  nameNumberProbe m (W 1) pre num=[W 0;W 0;j;d] -> PushRoom (constructorSchema CNum) m (W 1) ->
  NameNumberStore
    (appendRecord (constructorSchema CNum) m (W 1) [pre;num] j (count (constructorSchema CNum) m (W 1)) (fnvPair pre num)) on
    persistent (push pairEq scratch (pre,num) dd (decode (makeHandle (constructorSchema CNum) (W 1) (count (constructorSchema CNum) m (W 1))))).
Proof.
  intros Store Probe Room; apply append_store_scratch with
    (mt:=nameNumberMatch m (W 1) pre num) (ex:=false) (qhash:=fnvPair pre num) (d:=d);
    [apply constructor_schema_wf|apply pair_eq_law|exact Store|apply name_number_record_frame|
     apply fingerprint_key_frame|apply name_number_new_record|apply name_number_match|apply name_number_query|
     apply name_number_hash|exact Probe|exact Room|reflexivity].
Qed.
Print Assumptions name_number_append_persistent.
Print Assumptions name_number_append_scratch.
End AguaLArenaNameNumberAppend.
