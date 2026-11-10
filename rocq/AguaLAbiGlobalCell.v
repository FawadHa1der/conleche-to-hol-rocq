(** The driver's mode offset is exactly the compiler's global offset.  Its
    ownership follows from the incoming ABI region, not a new permission. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryOwnership AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiRomMemory AguaLAbiMemoryFrame AguaLAbiRegionMemory.
Import ListNotations X64Words X64 X64MemoryOwnership AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiRomMemory AguaLAbiMemoryFrame AguaLAbiRegionMemory.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiGlobalCell.
Definition abiGlobalOffset t g := 16+24*(nb t+nw t)+8*romWords t+8*nxres t+8*g.
Theorem abi_global_offset t g : Z.of_nat (abiGlobalOffset t g)=globOff t g.
Proof. unfold abiGlobalOffset,globOff,globBase,resBase,romBase; repeat rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; ring. Qed.
Theorem abi_global_address t base input n pins np g :
  globalAddress (abiLayout t base input n pins np) g=base+abiGlobalOffset t g.
Proof. unfold globalAddress,globalStart,resultStart,descriptorEnd,abiLayout,abiGlobalOffset; cbn [tableAddress layoutTable]; lia. Qed.
Theorem abi_global_setup_address t d base input n pins np g : regs d R8=address base ->
  setupAddress d (abiGlobalOffset t g)=address (globalAddress (abiLayout t base input n pins np) g).
Proof. intro Base; change (setupCell (regs d) (abiGlobalOffset t g)=address (globalAddress (abiLayout t base input n pins np) g)).
  rewrite (@setup_cell_natural (regs d) base _ Base),abi_global_address; reflexivity. Qed.
Theorem abi_global_owned t d base size input n pins np g : abiTabOk t=true ->
  AbiGeom t base size input n pins np -> regs d R8=address base -> ZeroRegion (dmem d) base size -> g<ng t ->
  exists old,load 8 (dmem d) (setupAddress d (abiGlobalOffset t g))=Some old.
Proof.
  intros Check Geometry Base Zero Gg; rewrite (@abi_global_setup_address t d base input n pins np g Base).
  apply load_owned; intros j J; rewrite address_offset; exists (B 0); apply Zero.
  eapply abi_table_region; [exact Check|exact Geometry|apply global_in_table,global_cell; assumption].
Qed.
Print Assumptions abi_global_owned.
End AguaLAbiGlobalCell.
