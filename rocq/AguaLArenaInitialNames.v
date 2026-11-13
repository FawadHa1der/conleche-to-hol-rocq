(** Construct the complete empty name graph from the actual arena initializer.
    Its physical observation and recursive denotation are not input premises. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage
  AguaLPresizeTables AguaLArenaHandle AguaLArenaTable AguaLArenaSchemas AguaLArenaInitialStorage
  AguaLArenaNameGraph AguaLArenaNameDenotation AguaLArenaNameStores AguaLArenaNameStoreObservation.
Import X64Words AguaL AguaLAbiInitialHeap AguaLCapacity AguaLCapacityStage AguaLPresizeTables
  AguaLArenaHandle AguaLArenaTable AguaLArenaSchemas AguaLArenaInitialStorage AguaLArenaNameGraph
  AguaLArenaNameDenotation AguaLArenaNameStores AguaLArenaNameStoreObservation.
Unset Implicit Arguments.
Module AguaLArenaInitialNames.
Theorem empty_name_stores m : EmptyConstructorStores m -> NameStores emptyNameGraph m.
Proof.
  intro Stores; apply name_stores_join;
    [exact (Stores CAnon _ _ _ _ _ _)|exact (Stores CStr _ _ _ _ _ _)|exact (Stores CNum _ _ _ _ _ _)].
Qed.
Theorem empty_arena_names m : EmptyArenaStorage m -> NameStores emptyNameGraph m.
Proof. intros [_ [Stores _]]; apply empty_name_stores; exact Stores. Qed.
Theorem presized_name_stores slots input pins size mode value byteArray :
  ConstructorSlots slots -> CapacitiesN slots (setGlobal (loadHeap input pins size) mode value) ->
  NameStores emptyNameGraph
    (presizeTablesMem (setGlobal (loadHeap input pins size) mode value) byteArray 5 28 30).
Proof.
  intros Slots Caps; apply empty_arena_names, presized_arena_storage with (slots:=slots); assumption.
Qed.
Lemma empty_name_view h : nameView emptyNameGraph h=None.
Proof.
  unfold nameView; cbn [emptyNameGraph nameScratchOpen]; destruct (Z.ltb (U h) hmodulus); [|reflexivity].
  destruct (negb (isWide (@decode NameKind h)) && ((Z.eqb (tier (@decode NameKind h)) 0) || false)); [|reflexivity].
  unfold nameRowsAt; destruct (Z.eqb (tier (@decode NameKind h)) 0); unfold nameNodeAt;
    cbn [emptyNameGraph persistentNames scratchNames emptyNameTables anonRows strRows numRows empty nodes];
    rewrite !nth_error_nil;
    destruct (Z.eqb (tag (@decode NameKind h)) 0); [reflexivity| |reflexivity|];
    destruct (Z.eqb (tag (@decode NameKind h)) 1); [reflexivity| |reflexivity|];
    destruct (Z.eqb (tag (@decode NameKind h)) 2); reflexivity.
Qed.
Theorem empty_name_denotation h tree : ~NameDenotes emptyNameGraph h tree.
Proof. intro D; inversion D; rewrite empty_name_view in *; discriminate. Qed.
Print Assumptions presized_name_stores.
Print Assumptions empty_name_denotation.
End AguaLArenaInitialNames.
