(** Region zeros establish the stack/result ownership and global values
    required by the compiler after concrete ABI initialization. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryOwnership AguaLTable AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiRelative AguaLAbiArraySlots AguaLAbiArrayBounds
  AguaLAbiStores AguaLAbiValueBounds AguaLAbiDescriptorMemory AguaLAbiMemoryFrame AguaLAbiZeroWords.
Import ListNotations X64Words X64 X64MemoryOwnership AguaLTable AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiRelative AguaLAbiArraySlots AguaLAbiArrayBounds
  AguaLAbiStores AguaLAbiValueBounds AguaLAbiDescriptorMemory AguaLAbiMemoryFrame AguaLAbiZeroWords.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLAbiRegionMemory.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Lemma abi_table_region_bound t base size input n pins np : abiTabOk t=true -> AbiGeom t base size input n pins np ->
  tableSaveEnd t<size.
Proof.
  intros Check Geometry; destruct (@abi_table_checked t Check) as [_ [Table _]].
  pose proof abi_table_half_slot; pose proof (@abi_slots_at_least_two t Check); pose proof abi_slot_positive.
  destruct Geometry; unfold abiNeed in *; nia.
Qed.
Lemma abi_table_region t base size input n pins np x : abiTabOk t=true -> AbiGeom t base size input n pins np ->
  InTable (abiLayout t base input n pins np) x -> base<=x<base+size.
Proof.
  intros Check Geometry [Lower Upper]; pose proof (@abi_table_region_bound t base size input n pins np Check Geometry).
  pose proof (@abi_table_size t base input n pins np); cbn [abiLayout tableAddress] in Lower; lia.
Qed.
Lemma abi_stack_region t base size input n pins np x : abiTabOk t=true -> AbiGeom t base size input n pins np ->
  InStack (abiLayout t base input n pins np) x -> base<=x<base+size.
Proof.
  intros Check Geometry Stack; pose proof (@abi_slots_at_least_two t Check); pose proof abi_stack_within_slot.
  destruct Geometry; unfold InStack in Stack; cbn [abiLayout stackLow stackHigh] in Stack; unfold abiNeed in *; nia.
Qed.
Theorem initialized_stack_owned t registers base size input n pins np m x : abiTabOk t=true ->
  AbiGeom t base size input n pins np -> ZeroRegion m base size -> InStack (abiLayout t base input n pins np) x ->
  Owned (initializedMemory registers t m) (address x).
Proof. intros Check Geometry Zero Stack; eapply initialized_region_owned; [exact Zero|eapply abi_stack_region; eauto]. Qed.
Theorem initialized_result_owned t registers base size input n pins np m x : abiTabOk t=true ->
  AbiGeom t base size input n pins np -> ZeroRegion m base size -> InResult (abiLayout t base input n pins np) x ->
  Owned (initializedMemory registers t m) (address x).
Proof. intros Check Geometry Zero Result; eapply initialized_region_owned; [exact Zero|eapply abi_table_region; eauto using result_in_table]. Qed.
Lemma initialized_descriptor_end t base input n pins np :
  descriptorEnd (abiLayout t base input n pins np)=base+8*List.length (abiVals t).
Proof. rewrite abi_values_size; unfold descriptorEnd,abiLayout; cbn [tableAddress layoutTable]; lia. Qed.
Theorem initialized_global_zero t registers base size input n pins np m g : abiTabOk t=true ->
  AbiGeom t base size input n pins np -> registers R8=address base -> ZeroRegion m base size -> g<ng t ->
  load 8 (initializedMemory registers t m) (address (globalAddress (abiLayout t base input n pins np) g))=Some 0%Z.
Proof.
  intros Check Geometry Base Zero Gg; apply load_zero_bytes; intros j J.
  assert (Cell:InGlobal (abiLayout t base input n pins np) (globalAddress (abiLayout t base input n pins np) g+j))
    by (apply global_cell; assumption).
  pose proof (@abi_table_region t base size input n pins np _ Check Geometry (global_in_table Cell)) as Region.
  eapply initialized_zero_after; eauto; [|lia].
  rewrite <- (@initialized_descriptor_end t base input n pins np); unfold InGlobal,globalStart,resultStart in Cell; lia.
Qed.
Print Assumptions initialized_global_zero.
End AguaLAbiRegionMemory.
