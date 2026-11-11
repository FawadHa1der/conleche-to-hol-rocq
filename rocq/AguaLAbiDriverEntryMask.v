(** Discharge the remaining driver frame exclusions from its existing ABI
    region and caller-stack bounds. No new saved-memory premise is needed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames AguaLTable AguaLPhysicalLayout AguaLPhysicalRegions
  AguaLPhysicalGlobalRegions AguaLProtectedMemory AguaLExternalMask AguaLTrampolineEnteringFrame
  AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiCall AguaLAbiCallerLayout AguaLAbiArrayBounds
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreStep AguaLAbiRomMemory AguaLAbiMemoryFrame
  AguaLAbiGlobalCell AguaLAbiExternalMask AguaLAbiDriverMask.
Import ListNotations X64Words X64 X64Frames AguaLTable AguaLPhysicalLayout AguaLPhysicalRegions
  AguaLPhysicalGlobalRegions AguaLProtectedMemory AguaLExternalMask AguaLTrampolineEnteringFrame
  AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiCall AguaLAbiCallerLayout AguaLAbiArrayBounds
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreStep AguaLAbiRomMemory AguaLAbiMemoryFrame
  AguaLAbiGlobalCell AguaLAbiExternalMask AguaLAbiDriverMask.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiDriverEntryMask.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem driver_saved_outside_initialization t base size input n pins np registers :
  abiTabOk t=true -> AbiGeom t base size input n pins np -> drvNeed t<=size ->
  registers R8=address base -> OutsideInitialization t registers (DriverSavedMask t base).
Proof.
  intros Check Geometry Need Base q Mask [j [J Same]].
  pose proof (driver_mask_coordinate t base size q Need (abi_geom_region _ _ _ _ _ _ _ Geometry) Mask) as Bounds.
  assert (Small:AbiGeom t base (abiNeed t) input n pins np).
  { eapply abi_geometry_shrink; [exact Geometry|lia|unfold drvNeed in Need; lia]. }
  pose proof (abi_values_within_region t base (abiNeed t) input n pins np Check Small) as Values.
  rewrite Same,(@setup_cell_natural registers base 0 Base),Nat.add_0_r in Bounds.
  rewrite coordinate_offset in Bounds; [lia|pose proof (abi_geom_region _ _ _ _ _ _ _ Geometry); unfold drvNeed in Need; lia].
Qed.
Theorem driver_saved_outside_mode t base size input n pins np d g :
  abiTabOk t=true -> AbiGeom t base size input n pins np -> drvNeed t<=size ->
  regs d R8=address base -> g<ng t ->
  forall q,DriverSavedMask t base q -> ~region (setupAddress d (abiGlobalOffset t g)) 8 q.
Proof.
  intros Check Geometry Need Base Gg q Mask Region.
  pose proof (driver_saved_outside_layout t base size input n pins np Check Geometry Need q Mask) as Outside.
  apply Outside; rewrite (@abi_global_setup_address t d base input n pins np g Base) in Region.
  eapply global_region_writable; [eapply abi_layout_correct; eassumption|exact Gg|exact Region].
Qed.
Theorem driver_saved_outside_entry t base size inputPointer pinPointer sp input pins target d :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target d -> drvNeed t<=size ->
  OutsideEntry (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) sp (DriverSavedMask t base).
Proof.
  intros Check Call Need q Mask.
  pose proof (driver_mask_coordinate t base size q Need (call_region_fit Call) Mask) as Bounds.
  pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call ltac:(unfold drvNeed in Need; lia)) as Geometry.
  assert (Small:AbiGeom t base (abiNeed t) inputPointer (List.length input) pinPointer (List.length pins)).
  { eapply abi_geometry_shrink; [exact Geometry|lia|unfold drvNeed in Need; lia]. }
  split.
  - intros [j [J Same]].
    pose proof (abi_save_inside t base (abiNeed t) inputPointer (List.length input) pinPointer (List.length pins)
      (tableEnd (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins))+j)
      Check Small ltac:(lia)) as Saved.
    rewrite Same,coordinate_offset in Bounds; [lia|pose proof (call_region_fit Call); unfold drvNeed in Need; lia].
  - intros [j [J Same]].
    pose proof (call_stack_room Call) as Room.
    destruct (call_caller Call (x:=sp-24+j) ltac:(lia)) as [_ [Separate _]].
    rewrite Same,coordinate_offset in Bounds; [lia|pose proof (call_stack_fit Call); lia].
Qed.
Print Assumptions driver_saved_outside_entry.
End AguaLAbiDriverEntryMask.
