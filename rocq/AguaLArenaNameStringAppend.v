(** Four-word string records preserve the full cons relation. The actual
    pool component and its fingerprint are carried through the concrete append. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom AguaLArenaAppendStore
  AguaLArenaFingerprintGrowth AguaLArenaNameGraphAppend AguaLArenaNamePhysical AguaLArenaNamePoolBytes
  AguaLArenaNameStringHash AguaLArenaNameStringRecord AguaLArenaNameStringMatch AguaLArenaNameStringRelation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendRecordRoom AguaLArenaAppendStore
  AguaLArenaFingerprintGrowth AguaLArenaNameGraphAppend AguaLArenaNamePhysical AguaLArenaNamePoolBytes
  AguaLArenaNameStringHash AguaLArenaNameStringRecord AguaLArenaNameStringMatch AguaLArenaNameStringRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameStringAppend.
Local Opaque U W nameStringHash.
Theorem name_string_new_record m pre o l : NewRecord (word*list nat) (constructorSchema CStr) NameStringConsRecord
  nameStringStoredHash (fun m t i q=>q=nameStringStoredHash m t i) m
  [pre;o;l;nameStringHash pre (namePoolBytes m o l)] (pre,namePoolBytes m o l)
  (nameStringHash pre (namePoolBytes m o l)) (nameStringHash pre (namePoolBytes m o l)).
Proof.
  intros t j T Room Closed.
  set (after:=appendRecord (constructorSchema CStr) m t [pre;o;l;nameStringHash pre (namePoolBytes m o l)] j
    (count (constructorSchema CStr) m t) (nameStringHash pre (namePoolBytes m o l))).
  assert (Fields:forall f,U f<4 -> field (constructorSchema CStr) after t (count (constructorSchema CStr) m t) f=
    getD (W 0) [pre;o;l;nameStringHash pre (namePoolBytes m o l)] (U f)).
  { intros f F; unfold after; apply append_complete_field;
      [apply constructor_schema_wf|exact Room|exact F|reflexivity]. }
  assert (Pool:namePoolBytes after o l=namePoolBytes m o l).
  { apply name_pool_bytes_frame; unfold after; apply append_array_frame;
      intro E; apply (f_equal arr) in E; discriminate. }
  unfold NameStringConsRecord,NameStringRecord,nameStringStoredHash; cbn [fst snd].
  rewrite (Fields (W 0) eq_refl),(Fields (W 1) eq_refl),(Fields (W 2) eq_refl),(Fields (W 3) eq_refl).
  change (((pre=pre /\ namePoolBytes after o l=namePoolBytes m o l) /\
    nameStringHash pre (namePoolBytes m o l)=nameStringHash pre (namePoolBytes m o l)) /\
    nameStringHash pre (namePoolBytes m o l)=nameStringHash pre (namePoolBytes m o l) /\
    nameStringHash pre (namePoolBytes m o l)=nameStringHash pre (namePoolBytes m o l)).
  rewrite Pool; repeat split; reflexivity.
Qed.
Theorem name_string_append_persistent m persistent scratch pre o l j d dd :
  NameStringStore m false persistent scratch -> nameStringProbe m (W 0) pre o l=[W 0;W 0;j;d] ->
  PushRoom (constructorSchema CStr) m (W 0) ->
  NameStringStore
    (appendRecord (constructorSchema CStr) m (W 0) [pre;o;l;nameStringHash pre (namePoolBytes m o l)] j
      (count (constructorSchema CStr) m (W 0)) (nameStringHash pre (namePoolBytes m o l))) false
    (push nameStrEq persistent (pre,namePoolBytes m o l) dd
      (decode (makeHandle (constructorSchema CStr) (W 0) (count (constructorSchema CStr) m (W 0))))) scratch.
Proof.
  intros Store Probe Room; apply append_store_persistent with
    (mt:=fun i=>nameStringMatchValue m (W 0) i pre o l (nameStringHash pre (namePoolBytes m o l)))
    (ex:=false) (qhash:=nameStringHash pre (namePoolBytes m o l)) (d:=d);
    [apply constructor_schema_wf|exact name_str_eq|exact Store|apply name_string_record_frame|
     apply fingerprint_key_frame|apply name_string_new_record|apply name_string_match|apply name_string_query|
     intros i Match;exact (name_string_match_hash m (W 0) i pre o l _ Match)|exact Probe|exact Room|reflexivity].
Qed.
Theorem name_string_append_scratch m on persistent scratch pre o l j d dd :
  NameStringStore m on persistent scratch -> nameStringProbe m (W 1) pre o l=[W 0;W 0;j;d] ->
  PushRoom (constructorSchema CStr) m (W 1) ->
  NameStringStore
    (appendRecord (constructorSchema CStr) m (W 1) [pre;o;l;nameStringHash pre (namePoolBytes m o l)] j
      (count (constructorSchema CStr) m (W 1)) (nameStringHash pre (namePoolBytes m o l))) on
    persistent (push nameStrEq scratch (pre,namePoolBytes m o l) dd
      (decode (makeHandle (constructorSchema CStr) (W 1) (count (constructorSchema CStr) m (W 1))))).
Proof.
  intros Store Probe Room; apply append_store_scratch with
    (mt:=fun i=>nameStringMatchValue m (W 1) i pre o l (nameStringHash pre (namePoolBytes m o l)))
    (ex:=false) (qhash:=nameStringHash pre (namePoolBytes m o l)) (d:=d);
    [apply constructor_schema_wf|exact name_str_eq|exact Store|apply name_string_record_frame|
     apply fingerprint_key_frame|apply name_string_new_record|apply name_string_match|apply name_string_query|
     intros i Match;exact (name_string_match_hash m (W 1) i pre o l _ Match)|exact Probe|exact Room|reflexivity].
Qed.
Print Assumptions name_string_new_record.
Print Assumptions name_string_append_persistent.
Print Assumptions name_string_append_scratch.
End AguaLArenaNameStringAppend.
