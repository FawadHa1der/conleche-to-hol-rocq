(** Full name-store preservation from exact observations of the pool,
    controls and six name arrays. This also covers separate derived writes. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreObservation AguaLArenaColumnStore AguaLArenaNameAppendFrames AguaLArenaNamePoolBytes
  AguaLArenaNamePhysical AguaLArenaNameStringRecord AguaLArenaNameStringRelation AguaLArenaNameNumberRelation
  AguaLArenaNameStores AguaLArenaNameStoreObservation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaStoreObservation AguaLArenaColumnStore AguaLArenaNameAppendFrames AguaLArenaNamePoolBytes
  AguaLArenaNamePhysical AguaLArenaNameStringRecord AguaLArenaNameStringRelation AguaLArenaNameNumberRelation
  AguaLArenaNameStores AguaLArenaNameStoreObservation.
Unset Implicit Arguments.
Module AguaLArenaNameArrayObservation.
Theorem name_stores_observation graph m mf :
  StoreObservation (constructorSchema CAnon) m mf ->
  StoreObservation (constructorSchema CStr) m mf ->
  StoreObservation (constructorSchema CNum) m mf ->
  words mf (Tiered 0 false)=words m (Tiered 0 false) ->
  words mf (Tiered 0 true)=words m (Tiered 0 true) ->
  NameStores graph m -> NameStores graph mf.
Proof.
  intros A S N Low High [_ [Anon [Str Num]]]; apply name_stores_join.
  - eapply observed_store; [exact A|intros;exact I|intros;reflexivity|intros;assumption|exact Anon].
  - eapply observed_store; [exact S| | | |exact Str].
    + intros t i key; unfold NameStringConsRecord,NameStringRecord;
        rewrite !(observed_field (constructorSchema CStr) m mf t i _ S),
          (name_pool_bytes_frame m mf _ _ Low High); auto.
    + intros t i; unfold nameStringStoredHash; rewrite (observed_field (constructorSchema CStr) m mf t i _ S); reflexivity.
    + intros t i key; unfold nameStringStoredHash; rewrite (observed_field (constructorSchema CStr) m mf t i _ S); auto.
  - eapply observed_store; [exact N| | | |exact Num].
    + intros t i key; unfold NameNumberRecord; rewrite !(observed_field (constructorSchema CNum) m mf t i _ N); auto.
    + intros t i; unfold nameNumberHash; rewrite !(observed_field (constructorSchema CNum) m mf t i _ N); reflexivity.
    + intros t i key; unfold nameNumberHash; rewrite !(observed_field (constructorSchema CNum) m mf t i _ N); auto.
Qed.
Definition NameArray a := In a [0;1;33;34;35;36;37;38]%nat.
Definition NameArrayFrame m mf := forall a,NameArray (arr a) -> words mf a=words m a.
Theorem name_stores_array_frame graph m mf : NameArrayFrame m mf -> NameStores graph m -> NameStores graph mf.
Proof.
  intros Frame All; apply name_stores_observation with (m:=m); [| | | | |exact All].
  - split; [apply Frame; cbn [arr tier0]; unfold NameArray; simpl; tauto|intro t; split; apply Frame; cbn [arr tierA constructorSchema recordArray slotArray]; unfold NameArray; simpl; tauto].
  - split; [apply Frame; cbn [arr tier0]; unfold NameArray; simpl; tauto|intro t; split; apply Frame; cbn [arr tierA constructorSchema recordArray slotArray]; unfold NameArray; simpl; tauto].
  - split; [apply Frame; cbn [arr tier0]; unfold NameArray; simpl; tauto|intro t; split; apply Frame; cbn [arr tierA constructorSchema recordArray slotArray]; unfold NameArray; simpl; tauto].
  - apply Frame; cbn [arr]; unfold NameArray; simpl; tauto.
  - apply Frame; cbn [arr]; unfold NameArray; simpl; tauto.
Qed.
Print Assumptions name_stores_array_frame.
End AguaLArenaNameArrayObservation.
