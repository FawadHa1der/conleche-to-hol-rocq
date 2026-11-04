(** The actual table-save stores preserve the source heap and every byte
    outside their explicit external save area, while establishing the
    four words later loaded by ca_finish. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64FullFrame X64Ownership
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLProtectedMemory AguaLExternalMemory AguaLExternalMemoryFrame
  AguaLTrampolineSave AguaLTrampolineSaveMemory AguaLTrampolineSaved.
Import X64Words X64 X64Frames X64FullFrame X64Ownership
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLProtectedMemory AguaLExternalMemory AguaLExternalMemoryFrame
  AguaLTrampolineSave AguaLTrampolineSaveMemory AguaLTrampolineSaved.
Set Implicit Arguments.
Module AguaLTrampolineSavePhysical.
Theorem external_block_addresses G base size : ExternalBlock G base size -> (Z.of_nat (base+size)<wordModulus)%Z ->
  HeapDisjointAddresses G (region (address base) size).
Proof.
  intros Block Fit q [b [Byte Eq]]; subst q; rewrite coordinate_offset by lia.
  destruct (Block (base+b)%nat ltac:(lia)) as [_ [Array Table]]; auto.
Qed.
Theorem save_physical_frame G np d : np=entryArguments G -> U (regs d RDI)=Z.of_nat (tableAddress G) ->
  FullFrame (fun _=>False) (region (address (tableEnd G)) 32) d (saveState (layoutTable G) np d).
Proof.
  intros Count Table; constructor.
  - intros; apply save_registers.
  - intros q Outside; rewrite (@save_memory G np d Count Table); apply quad_outside,Outside.
  - reflexivity.
Qed.
Theorem save_physical_memory G np m d : LayoutOk G -> MemRel G m (dmem d) ->
  np=entryArguments G -> U (regs d RDI)=Z.of_nat (tableAddress G) ->
  ExternalBlock G (tableEnd G) 32 -> (Z.of_nat (tableEnd G+32)<wordModulus)%Z ->
  MemRel G m (dmem (saveState (layoutTable G) np d)) /\
  WordsAt (dmem (saveState (layoutTable G) np d)) (tableEnd G) (tableSaves d).
Proof.
  intros L Memory Count Table Block Fit; split.
  - eapply external_memory_full_frame; [exact L|exact Memory|apply external_block_addresses; eassumption|
      apply save_physical_frame; eassumption|apply save_ownership].
  - apply save_table_values; assumption.
Qed.
Print Assumptions save_physical_memory.
End AguaLTrampolineSavePhysical.
