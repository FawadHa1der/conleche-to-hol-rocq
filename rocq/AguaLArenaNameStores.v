(** One shared physical name invariant contains all three complete cons
    stores and the same recursively observed graph. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaNamePhysical AguaLArenaNullaryAppend
  AguaLArenaNameStringRelation AguaLArenaNameNumberRelation AguaLArenaNameFreshView
  AguaLArenaAnonCallObservation AguaLArenaStringFreshDenotation AguaLArenaNumberFreshDenotation
  AguaLArenaProtectedObservations AguaLArenaProtectedNameStores.
Import X64Words AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaNameGraph AguaLArenaNameGraphAppend AguaLArenaNamePhysical AguaLArenaNullaryAppend
  AguaLArenaNameStringRelation AguaLArenaNameNumberRelation AguaLArenaNameFreshView
  AguaLArenaAnonCallObservation AguaLArenaStringFreshDenotation AguaLArenaNumberFreshDenotation
  AguaLArenaProtectedObservations AguaLArenaProtectedNameStores.
Unset Implicit Arguments.
Module AguaLArenaNameStores.
Definition NameStores graph m := NameObserved graph m /\
  NullaryStore unit word NameKind (constructorSchema CAnon) m (nameScratchOpen graph)
    (anonRows (persistentNames graph)) (anonRows (scratchNames graph)) /\
  NameStringStore m (nameScratchOpen graph) (strRows (persistentNames graph)) (strRows (scratchNames graph)) /\
  NameNumberStore m (nameScratchOpen graph) (numRows (persistentNames graph)) (numRows (scratchNames graph)).
Theorem name_stores_string_after graph m mf scratch pre component dd :
  ConstructorFrame CStr m mf -> NameStores graph m ->
  NameObserved (stringAfter graph m scratch pre component dd) mf ->
  NameStringStore mf (nameScratchOpen graph)
    (strRows (persistentNames (stringAfter graph m scratch pre component dd)))
    (strRows (scratchNames (stringAfter graph m scratch pre component dd))) ->
  NameStores (stringAfter graph m scratch pre component dd) mf.
Proof.
  intros Frame [Obs [Anon [Str Num]]] After Store;split;[exact After|].
  pose proof (protected_name_anon CStr m mf _ _ _ ltac:(discriminate) Frame Anon) as A.
  pose proof (protected_name_number CStr m mf _ _ _ ltac:(discriminate) Frame Num) as N.
  destruct scratch;split;[exact A|split;[exact Store|exact N]|exact A|split;[exact Store|exact N]].
Qed.
Theorem name_stores_number_after graph m mf scratch pre num dd :
  ConstructorFrame CNum m mf -> NameStores graph m ->
  NameObserved (numberAfter graph m scratch pre num dd) mf ->
  NameNumberStore mf (nameScratchOpen graph)
    (numRows (persistentNames (numberAfter graph m scratch pre num dd)))
    (numRows (scratchNames (numberAfter graph m scratch pre num dd))) ->
  NameStores (numberAfter graph m scratch pre num dd) mf.
Proof.
  intros Frame [Obs [Anon [Str Num]]] After Store;split;[exact After|].
  pose proof (protected_name_anon CNum m mf _ _ _ ltac:(discriminate) Frame Anon) as A.
  pose proof (protected_name_string CNum m mf _ _ _ ltac:(discriminate) Frame Str) as S.
  destruct scratch;split;[exact A|split;[exact S|exact Store]|exact A|split;[exact S|exact Store]].
Qed.
Theorem name_stores_anon_after graph m mf scratch dd :
  ConstructorFrame CAnon m mf -> NameStores graph m -> NameObserved (anonAfter graph scratch dd) mf ->
  NullaryStore unit word NameKind (constructorSchema CAnon) mf (nameScratchOpen graph)
    (anonRows (persistentNames (anonAfter graph scratch dd))) (anonRows (scratchNames (anonAfter graph scratch dd))) ->
  NameStores (anonAfter graph scratch dd) mf.
Proof.
  intros Frame [Obs [Anon [Str Num]]] After Store;split;[exact After|].
  pose proof (protected_name_string CAnon m mf _ _ _ ltac:(discriminate) Frame Str) as S.
  pose proof (protected_name_number CAnon m mf _ _ _ ltac:(discriminate) Frame Num) as N.
  destruct scratch;split;[exact Store|split;[exact S|exact N]|exact Store|split;[exact S|exact N]].
Qed.
Print Assumptions name_stores_string_after.
Print Assumptions name_stores_number_after.
Print Assumptions name_stores_anon_after.
End AguaLArenaNameStores.
