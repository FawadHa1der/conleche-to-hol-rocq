(** The driver's actual two saved words lie outside the phase-B layout
    and both trampoline write intervals. Their separation is derived from
    the existing sequential call and drvNeed, with no buffer geometry. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames AguaLPhysicalLayout AguaLPhysicalRegions
  AguaLProtectedMemory AguaLExternalMask AguaLTrampolineEnteringFrame AguaLAbiLayout AguaLAbiCallerLayout
  AguaLAbiDriverMask AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialRegions.
Import ListNotations X64Words X64 X64Memory X64Frames AguaLPhysicalLayout AguaLPhysicalRegions AguaLProtectedMemory
  AguaLExternalMask AguaLTrampolineEnteringFrame AguaLAbiLayout AguaLAbiCallerLayout AguaLAbiDriverMask
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialRegions.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialSaved.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem seq_driver_outside_layout t base size out hdrf ctlf hw :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> drvNeed t<=size ->
  (Z.of_nat (base+size)<wordModulus)%Z ->
  OutsideLayout (seqLayout t base out hdrf ctlf hw) (DriverSavedMask t base).
Proof.
  intros Check Params Need Fit q Mask; unfold WritableAddress,Writable.
  pose proof (driver_mask_coordinate t base size q Need Fit Mask) as Bounds.
  destruct (seq_region_separation t base (abiNeed t) out hdrf ctlf hw (Z.to_nat (U q))
    Check Params ltac:(lia) ltac:(unfold drvNeed in Need; lia) ltac:(right; lia))
    as [Stack [Arrays Table]].
  intros [AtStack|[AtArrays|[AtResult|AtGlobal]]].
  - exact (Stack AtStack).
  - exact (Arrays AtArrays).
  - apply Table,result_in_table,AtResult.
  - apply Table,global_in_table,AtGlobal.
Qed.
Theorem seq_driver_outside_entry t base size sp target d out hdrf ctlf hw :
  abiTabOk t=true -> SeqCall t base size sp target d -> drvNeed t<=size ->
  OutsideEntry (seqLayout t base out hdrf ctlf hw) sp (DriverSavedMask t base).
Proof.
  intros Check Call Need q Mask.
  pose proof (seq_call_region_fit _ _ _ _ _ _ Call) as Fit.
  pose proof (driver_mask_coordinate t base size q Need Fit Mask) as Bounds.
  assert (Small:AbiGeom t base (abiNeed t) 0 0 0 0).
  { apply seq_empty_geometry; [lia|unfold drvNeed in Need; lia]. }
  split.
  - intros [j [J Same]].
    pose proof (abi_save_inside t base (abiNeed t) 0 0 0 0
      (tableEnd (abiLayout t base 0 0 0 0)+j) Check Small ltac:(lia)) as Saved.
    change (q=offset (address (tableEnd (abiLayout t base 0 0 0 0))) j) in Same.
    rewrite Same,coordinate_offset in Bounds; [lia|unfold drvNeed in Need; lia].
  - intros [j [J Same]].
    pose proof (seq_call_stack_room _ _ _ _ _ _ Call) as Room.
    destruct (seq_call_caller _ _ _ _ _ _ Call (sp-24+j) ltac:(lia)) as [_ Separate].
    rewrite Same,coordinate_offset in Bounds; [unfold drvNeed in Need,Bounds; lia|].
    pose proof (seq_call_stack_fit _ _ _ _ _ _ Call); lia.
Qed.
Print Assumptions seq_driver_outside_entry.
End AguaLAbiSequentialSaved.
