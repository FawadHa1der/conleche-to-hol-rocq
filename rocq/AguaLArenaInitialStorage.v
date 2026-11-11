(** All physical components of the initial arena: 19 two-tier stores,
    the tagged pool and four walk memos.  Empty-store correspondence is
    polymorphic in each node/derived type and record relation, so later
    concrete ConRon node interpretations instantiate this theorem directly.
    This is initialization, not a theorem about arena mutation or parsing. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage
  AguaLPresizeTables AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaRelation AguaLArenaInitialStore AguaLArenaPool AguaLArenaInitialMemos AguaLArenaColumns.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage
  AguaLPresizeTables AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaRelation AguaLArenaInitialStore AguaLArenaPool AguaLArenaInitialMemos AguaLArenaColumns.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaInitialStorage.
Definition ConstructorSlots slots := forall c,
  In (CapacitySlot (tier0 (slotArray (constructorSchema c))) true) slots /\
  In (CapacitySlot (Tiered (slotArray (constructorSchema c)) true) true) slots.
Definition EmptyConstructorStores m := forall c A D eq R hash keyPredicate,
  StoreRelation A D (constructorKind c) (constructorSchema c) eq R hash keyPredicate m false
    (empty A (handle (constructorKind c)) D) (empty A (handle (constructorKind c)) D).
Definition EmptyArenaStorage m := PoolOK m /\ EmptyConstructorStores m /\ EmptyWalkMemos m.
Theorem presized_constructor_stores slots input pins size mode value byteArray :
  ConstructorSlots slots -> CapacitiesN slots (setGlobal (loadHeap input pins size) mode value) ->
  EmptyConstructorStores (presizeTablesMem (setGlobal (loadHeap input pins size) mode value) byteArray 5 28 30).
Proof.
  intros Members Caps c A D eq R hash keyPredicate; apply presized_store_empty with (slots:=slots).
  - exact (proj1 (Members c)).
  - exact (proj2 (Members c)).
  - apply constructor_control_room.
  - discriminate.
  - discriminate.
  - discriminate.
  - exact Caps.
Qed.
Theorem presized_arena_storage slots input pins size mode value byteArray :
  ConstructorSlots slots -> CapacitiesN slots (setGlobal (loadHeap input pins size) mode value) ->
  EmptyArenaStorage (presizeTablesMem (setGlobal (loadHeap input pins size) mode value) byteArray 5 28 30).
Proof.
  intros Slots Caps; split; [apply presized_pool with (slots:=slots); try discriminate; exact Caps|split].
  - apply presized_constructor_stores with (slots:=slots); assumption.
  - apply presized_walk_memos with (slots:=slots); exact Caps.
Qed.
Theorem initial_derived_relations A I D fallback P :
  DerivedRelation A I D fallback (empty A I D) P.
Proof. apply derived_empty. Qed.
Print Assumptions presized_arena_storage.
End AguaLArenaInitialStorage.
