(** The five level slot arrays start zeroed. Each tier has the ABI
    word capacity. Reconstruct all five complete empty stores already
    at the loaded entry, before any successful command. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLAbiBinaryValues
  AguaLAbiInitialHeap AguaLPresizeLoaded AguaLArenaMemory AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable AguaLArenaSlots
  AguaLArenaRelation AguaLArenaEmptySlots AguaLArenaColumns
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaColumnWordRelation
  AguaLArenaColumnPackedRelation AguaLArenaLevelGraph AguaLArenaLevelStores
  AguaLPendingSliceHandoff AguaLPendingTempListPiStore AguaLPendingTempListPiTables
  AguaCheckerTable.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLAbiBinaryValues AguaLAbiInitialHeap
  AguaLPresizeLoaded AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaSlots AguaLArenaRelation AguaLArenaEmptySlots AguaLArenaColumns
  AguaLArenaNullaryAppend AguaLArenaWordAppend AguaLArenaColumnWordRelation
  AguaLArenaColumnPackedRelation AguaLArenaLevelGraph AguaLArenaLevelStores
  AguaLPendingSliceHandoff AguaLPendingTempListPiStore AguaLPendingTempListPiTables.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiInitial.
Lemma ctl : abiSizeZ checkerTable (tier0 1) = 256.
Proof. vm_compute. reflexivity. Qed.
Lemma size f u : abiSizeZ checkerTable (tierA (slotArray (constructorSchema (family f))) u) =
  4294967296.
Proof.
  unfold tierA. destruct (negb (Z.eqb (Z.land (U u) 1) 0));destruct f;reflexivity.
Qed.
Local Opaque checkerTable abiWords abiSz Nat.pow W U.
Section Entry.
Variables input pins : list X64Words.byte.
Local Notation initial := (loaded input pins).
Lemma words_length a : Z.of_nat (List.length (words initial a)) = abiSizeZ checkerTable a.
Proof.
  change (Z.of_nat (List.length (repeat (W 0) (abiSz checkerTable a))) =
    abiSizeZ checkerTable a). rewrite repeat_length,abi_size_binary. reflexivity.
Qed.
Lemma empty_read a i : readWord initial a i = W 0.
Proof. unfold readWord,loaded,initialHeap. exact (load_heap_zero _ _ _ _ _ _ _). Qed.
Lemma relation f A D eq R hash KP :
  StoreRelation A D LevelKind (constructorSchema (family f)) eq R hash KP
    initial false (AguaLArenaTable.empty A (handle LevelKind) D)
      (AguaLArenaTable.empty A (handle LevelKind) D).
Proof.
  apply store_relation_empty.
  - rewrite words_length,ctl. apply constructor_control_room.
  - intro x. apply empty_read.
  - split;apply zero_tier_layout;first [intro i;apply empty_read|rewrite words_length,size;lia].
  - intros t j _ _. apply zero_tier_slots. intro i. apply empty_read.
Qed.
Theorem graph : LevelStores emptyLevelGraph initial.
Proof.
  split;[exact (relation Zero _ _ _ _ _ _)|].
  split;[split;[exact (relation Succ _ _ _ _ _ _)|split;apply column_empty]|].
  split;[split;[exact (relation Max _ _ _ _ _ _)|split;apply column_empty]|].
  split;[split;[exact (relation IMax _ _ _ _ _ _)|split;apply column_empty]|].
  exact (relation Param _ _ _ _ _ _).
Qed.
Theorem live : Live initial.
Proof. exact (stores _ _ graph). Qed.
End Entry.
End AguaLPendingTempListPiInitial.
Print Assumptions AguaLPendingTempListPiInitial.graph AguaLPendingTempListPiInitial.live.
