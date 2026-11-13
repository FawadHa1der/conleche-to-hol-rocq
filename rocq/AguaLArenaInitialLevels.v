(** The actual arena initializer constructs all five complete level stores.
    Their logical graph and physical metadata observations are derived. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
  AguaLArenaHandle AguaLArenaTable AguaLArenaSchemas AguaLArenaColumns AguaLArenaInitialStorage
  AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaLevelStores
  AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaInitialNames.
Import X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
  AguaLArenaHandle AguaLArenaTable AguaLArenaSchemas AguaLArenaColumns AguaLArenaInitialStorage
  AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaLevelStores
  AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaInitialNames.
Unset Implicit Arguments.
Module AguaLArenaInitialLevels.
Theorem empty_level_stores m : EmptyConstructorStores m -> LevelStores emptyLevelGraph m.
Proof.
  intro Stores; split; [exact (Stores CZero _ _ _ _ _ _)|].
  split; [split; [exact (Stores CSucc _ _ _ _ _ _)|split;apply column_empty]|].
  split; [split; [exact (Stores CMax _ _ _ _ _ _)|split;apply column_empty]|].
  split; [split; [exact (Stores CIMax _ _ _ _ _ _)|split;apply column_empty]|].
  exact (Stores CParam _ _ _ _ _ _).
Qed.
Theorem empty_arena_levels m : EmptyArenaStorage m ->
  NameStores emptyNameGraph m /\ LevelStores emptyLevelGraph m /\ LevelConstructed emptyLevelGraph /\
  LevelObserved emptyLevelGraph m.
Proof.
  intros Empty; pose proof (empty_level_stores m (proj1 (proj2 Empty))) as Stores.
  split; [apply empty_arena_names;exact Empty|].
  split; [exact Stores|]; split; [constructor|apply level_stores_observed;exact Stores].
Qed.
Theorem presized_level_stores slots input pins size mode value byteArray :
  ConstructorSlots slots -> CapacitiesN slots (setGlobal (loadHeap input pins size) mode value) ->
  LevelStores emptyLevelGraph (presizeTablesMem (setGlobal (loadHeap input pins size) mode value) byteArray 5 28 30).
Proof.
  intros Slots Caps; apply empty_level_stores, presized_constructor_stores with (slots:=slots); assumption.
Qed.
Lemma empty_level_view h : levelView emptyLevelGraph h=None.
Proof.
  unfold levelView; cbn [emptyLevelGraph levelScratchOpen]; destruct (Z.ltb (U h) hmodulus); [|reflexivity].
  destruct (negb (isWide (@decode LevelKind h)) && ((Z.eqb (tier (@decode LevelKind h)) 0) || false)); [|reflexivity].
  unfold levelRowsAt; destruct (Z.eqb (tier (@decode LevelKind h)) 0); unfold levelNodeAt;
    cbn [emptyLevelGraph persistentLevels scratchLevels emptyLevelTables zeroRows succRows maxRows imaxRows paramRows empty nodes];
    rewrite !nth_error_nil;
    destruct (Z.eqb (tag (@decode LevelKind h)) 0); [reflexivity| |reflexivity|];
    destruct (Z.eqb (tag (@decode LevelKind h)) 1); [reflexivity| |reflexivity|];
    destruct (Z.eqb (tag (@decode LevelKind h)) 2); [reflexivity| |reflexivity|];
    destruct (Z.eqb (tag (@decode LevelKind h)) 3); [reflexivity| |reflexivity|];
    destruct (Z.eqb (tag (@decode LevelKind h)) 4); reflexivity.
Qed.
Theorem empty_level_denotation N names fuel h : denoteLevel N names emptyLevelGraph fuel h=None.
Proof. destruct fuel; [reflexivity|cbn [denoteLevel];rewrite empty_level_view;reflexivity]. Qed.
Print Assumptions empty_arena_levels.
Print Assumptions presized_level_stores.
Print Assumptions empty_level_denotation.
End AguaLArenaInitialLevels.
