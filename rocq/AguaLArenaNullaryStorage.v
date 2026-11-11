(** Shared arena state after zero/anonymous interning: both logical stores,
    all seventeen other empty stores, the pool and all four empty walk memos. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaPool AguaLArenaInitialMemos AguaLArenaInitialStorage
  AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaProtectedObservations AguaLArenaProtectedPool
  AguaLArenaProtectedEmptyStore AguaLArenaProtectedMemos AguaLArenaProtectedNullary.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaRelation AguaLArenaPool AguaLArenaInitialMemos AguaLArenaInitialStorage
  AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaProtectedObservations AguaLArenaProtectedPool
  AguaLArenaProtectedEmptyStore AguaLArenaProtectedMemos AguaLArenaProtectedNullary.
Unset Implicit Arguments.
Module AguaLArenaNullaryStorage.
Definition EmptyOtherStores m on := forall c,c<>CZero -> c<>CAnon -> forall A D eq R hash KP,
  StoreRelation A D (constructorKind c) (constructorSchema c) eq R hash KP m on
    (empty A (handle (constructorKind c)) D) (empty A (handle (constructorKind c)) D).
Definition NullaryStorage DZ DA m on zp zs ap ass :=
  PoolOK m /\ EmptyOtherStores m on /\ EmptyWalkMemos m /\
  NullaryStore zeroNode DZ LevelKind (constructorSchema CZero) m on zp zs /\
  NullaryStore anonNode DA NameKind (constructorSchema CAnon) m on ap ass.
Theorem empty_nullary_storage DZ DA m : EmptyArenaStorage m ->
  NullaryStorage DZ DA m false (empty zeroNode (handle LevelKind) DZ) (empty zeroNode (handle LevelKind) DZ)
    (empty anonNode (handle NameKind) DA) (empty anonNode (handle NameKind) DA).
Proof.
  intros [Pool [Stores Memos]]; split; [exact Pool|split].
  - intros c NotZero NotAnon A D eq R hash KP; apply Stores.
  - split; [exact Memos|split; [exact (Stores CZero _ _ _ _ _ _)|exact (Stores CAnon _ _ _ _ _ _)]].
Qed.
Theorem nullary_storage_zero DZ DA m m' on zp zs ap ass zp' zs' :
  NullaryStorage DZ DA m on zp zs ap ass -> ConstructorFrame CZero m m' ->
  NullaryStore zeroNode DZ LevelKind (constructorSchema CZero) m' on zp' zs' ->
  NullaryStorage DZ DA m' on zp' zs' ap ass.
Proof.
  intros [Pool [Others [Memos [Zero Anon]]]] Frame Updated; split.
  - apply protected_pool_ok with (c:=CZero) (m:=m); assumption.
  - split.
    + intros c NotZero NotAnon A D eq R hash KP; apply protected_empty_store with (c:=CZero) (m:=m).
      * congruence.
      * exact Frame.
      * apply Others; assumption.
    + split; [apply protected_empty_walk_memos with (c:=CZero) (m:=m); assumption|].
      split; [exact Updated|apply protected_nullary_store with (c:=CZero) (m:=m); try discriminate; assumption].
Qed.
Theorem nullary_storage_anon DZ DA m m' on zp zs ap ass ap' ass' :
  NullaryStorage DZ DA m on zp zs ap ass -> ConstructorFrame CAnon m m' ->
  NullaryStore anonNode DA NameKind (constructorSchema CAnon) m' on ap' ass' ->
  NullaryStorage DZ DA m' on zp zs ap' ass'.
Proof.
  intros [Pool [Others [Memos [Zero Anon]]]] Frame Updated; split.
  - apply protected_pool_ok with (c:=CAnon) (m:=m); assumption.
  - split.
    + intros c NotZero NotAnon A D eq R hash KP; apply protected_empty_store with (c:=CAnon) (m:=m).
      * congruence.
      * exact Frame.
      * apply Others; assumption.
    + split; [apply protected_empty_walk_memos with (c:=CAnon) (m:=m); assumption|].
      split; [apply protected_nullary_store with (c:=CAnon) (m:=m); try discriminate; assumption|exact Updated].
Qed.
Print Assumptions nullary_storage_zero.
Print Assumptions nullary_storage_anon.
End AguaLArenaNullaryStorage.
