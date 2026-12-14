(** Exact descriptor writes for the generated table and the extracted
    bytes of ca_setup. Ownership, code loading and separation are explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64SetupStoreSequence X64SetupStoreCheck X64CheckerStoreImage
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiBinaryValues AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64SetupStoreSequence X64SetupStoreCheck X64CheckerStoreImage
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiBinaryValues.
Open Scope list_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module X64CheckerStores.

Lemma checker_groups_match : SequenceMatches 0 checkerGroups (abiVals checkerTable).
Proof.
  apply groups_sound. rewrite <- abi_values_binary. vm_compute. reflexivity.
Qed.

Lemma checker_group_count : List.length checkerGroups = 5361.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.

Lemma checker_instruction_count : sequenceSteps checkerGroups = 10901.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.

Lemma checker_store_extent : List.length (sequenceBytes checkerGroups) = 87904.
Proof. apply Nat.eqb_eq. vm_compute. reflexivity. Qed.

Local Opaque checkerGroups checkerTable sequenceBytes storeRun abiVals.
Theorem checker_stores_execute d p suffix :
  BytesAt (dmem d) p (sequenceBytes checkerGroups ++ suffix) ->
  StoresApart d p 0 checkerGroups suffix ->
  SetupOwned 0 (abiVals checkerTable) d ->
  storeRun 10901
    (fun s => pc s = offset p 87904 /\
      SetupStoresResult 0 (abiVals checkerTable) d (machine s) /\
      BytesAt (dmem (machine s)) (pc s) suffix)
    (State d p).
Proof.
  rewrite <- checker_instruction_count, <- checker_store_extent.
  exact (actual_abi_store_sequence checkerTable checkerGroups d p suffix checker_groups_match).
Qed.
End X64CheckerStores.
Print Assumptions X64CheckerStores.checker_stores_execute.
