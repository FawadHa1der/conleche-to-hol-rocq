(** Concrete constructor frames preserve all other name-cons stores,
    including pooled components, fingerprints and occupied-slot reachability. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNamePoolBytes AguaLArenaNameAppendFrames
  AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedStore
  AguaLArenaNullaryAppend AguaLArenaNameNumberRelation AguaLArenaNameStringRecord AguaLArenaNameStringRelation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNamePoolBytes AguaLArenaNameAppendFrames
  AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedStore
  AguaLArenaNullaryAppend AguaLArenaNameNumberRelation AguaLArenaNameStringRecord AguaLArenaNameStringRelation.
Unset Implicit Arguments.
Module AguaLArenaProtectedNameStores.
Local Opaque U W.
Theorem protected_name_pool c m mf : ConstructorFrame c m mf -> forall o l,namePoolBytes mf o l=namePoolBytes m o l.
Proof.
  intros Frame o l;apply name_pool_bytes_frame;apply (frame_arrays _ _ _ _ _ Frame);
    destruct (constructor_pool_separate c) as [R S]; cbn [arr tier0];try congruence;discriminate.
Qed.
Theorem protected_name_anon c m mf on persistent scratch : c<>CAnon -> ConstructorFrame c m mf ->
  NullaryStore unit word NameKind (constructorSchema CAnon) m on persistent scratch ->
  NullaryStore unit word NameKind (constructorSchema CAnon) mf on persistent scratch.
Proof.
  intros Different Frame Rel; eapply protected_store;
    [exact Different|exact Frame|intros;exact I|intros;reflexivity|intros;assumption|exact Rel].
Qed.
Theorem protected_name_number c m mf on persistent scratch : c<>CNum -> ConstructorFrame c m mf ->
  NameNumberStore m on persistent scratch -> NameNumberStore mf on persistent scratch.
Proof.
  intros Different Frame Rel; eapply protected_store;
    [exact Different|exact Frame| | | |exact Rel].
  - intros t i a;unfold NameNumberRecord;
      rewrite !(protected_constructor_field c CNum m mf t i _ Different Frame);auto.
  - intros t i;unfold nameNumberHash;
      rewrite !(protected_constructor_field c CNum m mf t i _ Different Frame);reflexivity.
  - intros t i key;unfold nameNumberHash;
      rewrite !(protected_constructor_field c CNum m mf t i _ Different Frame);auto.
Qed.
Theorem protected_name_string c m mf on persistent scratch : c<>CStr -> ConstructorFrame c m mf ->
  NameStringStore m on persistent scratch -> NameStringStore mf on persistent scratch.
Proof.
  intros Different Frame Rel; eapply protected_store;
    [exact Different|exact Frame| | | |exact Rel].
  - intros t i a;unfold NameStringConsRecord,NameStringRecord;
      rewrite !(protected_constructor_field c CStr m mf t i _ Different Frame),
        (protected_name_pool c m mf Frame);auto.
  - intros t i;unfold nameStringStoredHash;
      rewrite (protected_constructor_field c CStr m mf t i _ Different Frame);reflexivity.
  - intros t i key;unfold nameStringStoredHash;
      rewrite (protected_constructor_field c CStr m mf t i _ Different Frame);auto.
Qed.
Print Assumptions protected_name_anon.
Print Assumptions protected_name_number.
Print Assumptions protected_name_string.
End AguaLArenaProtectedNameStores.
