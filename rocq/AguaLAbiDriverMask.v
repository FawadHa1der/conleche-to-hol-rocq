(** Locate the two real driver-save words just past abiNeed. Their
    separation from the compiler layout follows from the original ABI
    buffer/region geometry and drvNeed, including table-relative arrays. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames AguaLTable AguaLPhysicalLayout AguaLPhysicalRegions
  AguaLProtectedMemory AguaLExternalMask AguaLAbiLayout AguaLAbiArraySlots
  AguaLAbiSeparation AguaLAbiRegionMemory.
Import ListNotations X64Words X64 X64Frames AguaLTable AguaLPhysicalLayout AguaLPhysicalRegions
  AguaLProtectedMemory AguaLExternalMask AguaLAbiLayout AguaLAbiArraySlots
  AguaLAbiSeparation AguaLAbiRegionMemory.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiDriverMask.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Definition DriverSavedMask t base := region (address (base+abiNeed t)) 16.
Lemma abi_geometry_shrink t base size input n pins np smaller :
  AbiGeom t base size input n pins np -> abiNeed t<=smaller -> smaller<=size ->
  AbiGeom t base smaller input n pins np.
Proof.
  intros [Need Region Input Pins InputSep PinSep Buffers] Lower Upper; constructor; try assumption; try lia.
  - intros x X; specialize (InputSep x X); lia.
  - intros x X; specialize (PinSep x X); lia.
Qed.
Lemma driver_mask_coordinate t base size q : drvNeed t<=size ->
  (Z.of_nat (base+size)<wordModulus)%Z -> DriverSavedMask t base q ->
  base+abiNeed t<=Z.to_nat (U q)<base+drvNeed t.
Proof.
  intros Need Fit [k [K ->]]; unfold drvNeed in *; rewrite coordinate_offset by lia; lia.
Qed.
Theorem driver_saved_outside_regions t base size input n pins np x : abiTabOk t=true ->
  AbiGeom t base size input n pins np -> drvNeed t<=size ->
  base+abiNeed t<=x<base+drvNeed t ->
  ~InStack (abiLayout t base input n pins np) x /\
  ~InArrays (abiLayout t base input n pins np) x /\
  ~InTable (abiLayout t base input n pins np) x.
Proof.
  intros Check Geometry Need X.
  assert (Small:AbiGeom t base (abiNeed t) input n pins np).
  { eapply abi_geometry_shrink; [exact Geometry|lia|unfold drvNeed in Need; lia]. }
  split.
  - intro Stack; pose proof (@abi_stack_region t base (abiNeed t) input n pins np x Check Small Stack); lia.
  - split.
    + intros [p [Bound Array]].
      destruct (@abi_array_locations t base input n pins np p x Check Bound Array)
        as [[Zero Input]|[[One Pins]|[Lower Word]]].
      * pose proof (abi_geom_input_region _ _ _ _ _ _ _ Geometry x Input); lia.
      * pose proof (abi_geom_pins_region _ _ _ _ _ _ _ Geometry x Pins); lia.
      * pose proof (@abi_word_region t base input n pins np p x Check Lower Bound Word); lia.
    + intro Table; pose proof (@abi_table_region t base (abiNeed t) input n pins np x Check Small Table); lia.
Qed.
Theorem driver_saved_outside_layout t base size input n pins np : abiTabOk t=true ->
  AbiGeom t base size input n pins np -> drvNeed t<=size ->
  OutsideLayout (abiLayout t base input n pins np) (DriverSavedMask t base).
Proof.
  intros Check Geometry Need q Q; unfold WritableAddress,Writable.
  pose proof (driver_mask_coordinate t base size q Need (abi_geom_region _ _ _ _ _ _ _ Geometry) Q) as Bounds.
  destruct (driver_saved_outside_regions t base size input n pins np _ Check Geometry Need Bounds)
    as [Stack [Arrays Table]].
  intros [AtStack|[AtArray|[AtResult|AtGlobal]]].
  - apply Stack; exact AtStack.
  - exact (Arrays AtArray).
  - apply Table,result_in_table,AtResult.
  - apply Table,global_in_table,AtGlobal.
Qed.
Print Assumptions driver_saved_outside_layout.
End AguaLAbiDriverMask.
