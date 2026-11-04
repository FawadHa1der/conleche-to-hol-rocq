(** Discharge the complete shared write-separation invariant from Layout.Ok,
    MemRel, and the exact physical local-slot condition. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLCompileContext AguaLTable AguaLWriteSeparation
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit
  AguaLPhysicalArrayWrites AguaLPhysicalGlobalSafety.
Import X64Words X64 AguaLCompileContext AguaLTable AguaLWriteSeparation
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit
  AguaLPhysicalArrayWrites AguaLPhysicalGlobalSafety.
Set Implicit Arguments.
Module AguaLPhysicalWriteSeparation.
Theorem physical_write_separation G c l d F : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F -> SlotFit c F ->
  WriteSeparation c (layoutTable G) (layoutWorld G) l d.
Proof.
  intros L M T R Bounds Slots; constructor.
  - intros a Dom j Bound; eapply physical_byte_write_safe; eauto.
  - intros a Dom j Bound; eapply physical_word_write_safe; eauto.
  - intros a value Dom j Bound; eapply physical_tier_write_safe; eauto.
  - intros a value Dom j Bound; eapply physical_packed_write_safe; eauto.
  - intros g Gg; eapply physical_global_write_safe; eauto.
Qed.
Print Assumptions physical_write_separation.
End AguaLPhysicalWriteSeparation.
