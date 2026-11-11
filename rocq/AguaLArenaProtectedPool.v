(** Constructor-local source writes preserve the complete shared pool invariant. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaPool AguaLArenaProtectedMemory AguaLArenaProtectedObservations.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
  AguaLArenaProtectedMemory AguaLArenaProtectedObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProtectedPool.
Lemma constructor_pool_separate c :
  recordArray (constructorSchema c)<>0%nat /\ slotArray (constructorSchema c)<>0%nat /\
  recordArray (constructorSchema c)<>62%nat /\ slotArray (constructorSchema c)<>62%nat.
Proof. destruct c; cbn [constructorSchema recordArray slotArray]; intuition discriminate. Qed.
Theorem protected_pool_arrays c m m' t : ConstructorFrame c m m' ->
  words m' (tierA 0 t)=words m (tierA 0 t).
Proof.
  intro Frame; destruct (constructor_pool_separate c) as [R [S Rest]].
  apply (frame_arrays _ _ _ _ _ Frame); cbn [tierA arr]; try congruence.
  intro Same; apply (f_equal arr) in Same; discriminate.
Qed.
Theorem protected_pool_read c m m' x : ConstructorFrame c m m' -> poolRead m' x=poolRead m x.
Proof. intro Frame; unfold poolRead,readWord; rewrite (protected_pool_arrays c m m' _ Frame); reflexivity. Qed.
Theorem protected_pool_saved c m m' : ConstructorFrame c m m' -> poolSavedTop m'=poolSavedTop m.
Proof.
  intro Frame; destruct (constructor_pool_separate c) as [_ [_ [R S]]].
  unfold poolSavedTop,readWord; assert (Arrays:words m' (tier0 62)=words m (tier0 62)).
  { apply (frame_arrays _ _ _ _ _ Frame); cbn [tier0 arr]; try congruence; discriminate. }
  rewrite Arrays; reflexivity.
Qed.
Theorem protected_pool_capacity c m m' : ConstructorFrame c m m' -> poolCapacity m'=poolCapacity m.
Proof. intro Frame; unfold poolCapacity; rewrite !(frame_sizes _ _ _ _ _ Frame); reflexivity. Qed.
Theorem protected_pool_ok c m m' : ConstructorFrame c m m' -> PoolOK m -> PoolOK m'.
Proof.
  intros Frame Pool; unfold PoolOK,poolTop in *.
  rewrite (protected_pool_top c m m' Frame),(protected_pool_capacity c m m' Frame),
    (protected_pool_saved c m m' Frame),!(frame_sizes _ _ _ _ _ Frame); exact Pool.
Qed.
Print Assumptions protected_pool_ok.
End AguaLArenaProtectedPool.
