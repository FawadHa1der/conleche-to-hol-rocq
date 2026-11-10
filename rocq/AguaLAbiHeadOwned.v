(** Head guards preserve both the mapped setup cells and the exact byte
    function denoted by subsequent setup writes, even with nonzero globals. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Words AguaLAbiHead AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiDescriptorMemory.
Import ListNotations X64 X64Words AguaLAbiHead AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiDescriptorMemory.
Unset Implicit Arguments.
Module AguaLAbiHeadOwned.
Theorem setup_owned_head t d : SetupOwned 0 (abiVals t) d -> SetupOwned 0 (abiVals t) (headState t d).
Proof.
  intros Own i I; unfold setupAddress.
  destruct (abi_head_fields t d) as [Memory [_ [_ Registers]]].
  rewrite Registers by discriminate; rewrite Memory; apply Own,I.
Qed.
Theorem initialized_head_same t d :
  initializedMemory (regs (headState t d)) t (dmem (headState t d))=initializedMemory (regs d) t (dmem d).
Proof.
  destruct (abi_head_fields t d) as [Memory [_ [_ Registers]]]; rewrite Memory.
  unfold initializedMemory; apply setup_memory_registers; [exact Registers|apply abi_values_no_rax].
Qed.
Print Assumptions initialized_head_same.
End AguaLAbiHeadOwned.
