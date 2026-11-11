(** Execute ca_check_seq's real consecutive stores from its mapped-table
    calling convention. All layout and source-memory conclusions are
    constructed from the old arbitrary heap and the exact stored bytes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64MemoryOwnership AguaL AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLExternalMask AguaLAbiLayout AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoresExec AguaLAbiStoreContents
  AguaLAbiDescriptorMemory AguaLAbiExternalMask AguaLAbiSequential AguaLAbiSequentialLayout
  AguaLAbiSequentialDescriptors AguaLAbiSequentialStores AguaLAbiSequentialRepresentation AguaLAbiSequentialCall.
Import ListNotations X64Words X64 X64Hoare X64Frames X64MemoryOwnership AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLExternalMask AguaLAbiLayout AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoresExec AguaLAbiStoreContents
  AguaLAbiDescriptorMemory AguaLAbiExternalMask AguaLAbiSequential AguaLAbiSequentialLayout
  AguaLAbiSequentialDescriptors AguaLAbiSequentialStores AguaLAbiSequentialRepresentation AguaLAbiSequentialCall.
Unset Implicit Arguments.
Module AguaLAbiSequentialInitialize.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem seq_initialize_correct t base size sp target original input n pins np out hdrf ctlf hw m :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> SeqCall t base size sp target original ->
  MemRel (abiLayout t base input n pins np) m (dmem original) ->
  Triple (storesCode 0 (seqVals t out hdrf ctlf hw)) (fun d=>d=original)
    (fun ready=>SetupStoresResult 0 (seqVals t out hdrf ctlf hw) original ready /\
      LayoutOk (seqLayout t base out hdrf ctlf hw) /\
      MemRel (seqLayout t base out hdrf ctlf hw) (seqMem0 m out hdrf ctlf hw) (dmem ready) /\
      AbiDescriptors (seqLayout t base out hdrf ctlf hw) (dmem ready)).
Proof.
  intros Check Params Call Memory.
  eapply triple_weaken; [intros d Same; exact Same| |].
  - intros ready Stored; split; [exact Stored|split].
    + eapply seq_layout_correct; [exact Check|exact Params|].
      pose proof (seq_call_need _ _ _ _ _ _ Call); pose proof (seq_call_region_fit _ _ _ _ _ _ Call); lia.
    + split; rewrite (setup_stores_memory Stored).
      * eapply seq_initialized_memory; [exact Check|exact Params|exact (seq_call_need _ _ _ _ _ _ Call)|
          exact (seq_call_region_fit _ _ _ _ _ _ Call)|exact (seq_call_base _ _ _ _ _ _ Call)|exact Memory].
      * apply seq_initialized_descriptors; [exact Check|exact (seq_call_base _ _ _ _ _ _ Call)].
  - apply setup_stores_correct; [apply seq_values_no_rax|eapply seq_stores_owned; eassumption].
Qed.
Theorem seq_initialization_mask t registers out hdrf ctlf hw raw P : OutsideInitialization t registers P ->
  MemoryOn P raw (seqInitializedMemory registers t out hdrf ctlf hw raw).
Proof.
  intro Outside; constructor; [apply setup_stores_owned|].
  intros q Q; unfold seqInitializedMemory; apply setup_memory_outside; intros j J Same.
  apply (Outside q Q); exists j; split; [rewrite seq_values_length in J; exact J|exact Same].
Qed.
Print Assumptions seq_initialize_correct.
Print Assumptions seq_initialization_mask.
End AguaLAbiSequentialInitialize.
