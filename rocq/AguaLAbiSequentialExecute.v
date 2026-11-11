(** The complete real ca_check_seq entry, through its jump to ca_enter.
    Heap, descriptors, caller ownership and register effects are all
    derived from the stores and ordinary MOV instructions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64BranchHoare X64JumpHoare
  AguaL AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLExternalMask AguaLGenContract
  AguaLAbiLayout AguaLAbiStores AguaLAbiStoreMemory AguaLAbiDescriptorMemory AguaLAbiTail
  AguaLAbiGlobalRepresentation AguaLAbiSequential AguaLAbiSequentialDescriptors AguaLAbiSequentialCall
  AguaLAbiSequentialInitialize AguaLAbiSequentialGlobals AguaLAbiSequentialInput AguaLAbiSequentialFrame.
Import ListNotations X64Words X64 X64Parse X64Hoare X64BranchHoare X64JumpHoare AguaLTable
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLExternalMask AguaLGenContract AguaLAbiLayout
  AguaLAbiStores AguaLAbiStoreMemory AguaLAbiDescriptorMemory AguaLAbiTail AguaLAbiGlobalRepresentation
  AguaLAbiSequential AguaLAbiSequentialDescriptors AguaLAbiSequentialCall AguaLAbiSequentialInitialize
  AguaLAbiSequentialGlobals AguaLAbiSequentialInput AguaLAbiSequentialFrame.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialExecute.
Definition seqEntryCode t base mode plo phi out hdrf ctlf hw :=
  [Label "ca_check_seq"]++storesCode 0 (seqVals t out hdrf ctlf hw)++
  seqGlobalsCode (seqLayout t base out hdrf ctlf hw) mode plo phi++setupEnterCode.
Record SeqEntered t base sp mode plo phi out hdrf ctlf hw m original ready : Prop := {
  seq_entered_table : regs ready RDI=regs original R8;
  seq_entered_fuel : regs ready RSI=W (Z.of_nat abiFuelM);
  seq_entered_regs : forall r,r<>RAX -> r<>RDI -> r<>RSI -> regs ready r=regs original r;
  seq_entered_zmms : zmms ready=zmms original;
  seq_entered_layout : LayoutOk (seqLayout t base out hdrf ctlf hw);
  seq_entered_memory : MemRel (seqLayout t base out hdrf ctlf hw)
    (seqMem m mode plo phi out hdrf ctlf hw (regs original RSI) (regs original RDX)) (dmem ready);
  seq_entered_descriptors : AbiDescriptors (seqLayout t base out hdrf ctlf hw) (dmem ready);
  seq_entered_caller : MemoryOn (seqCallerMask sp) (dmem original) (dmem ready);
  seq_entered_effect : exists initialized,
    SetupStoresResult 0 (seqVals t out hdrf ctlf hw) original initialized /\
    ready=setupEnterState (seqGlobalsState (seqLayout t base out hdrf ctlf hw) mode plo phi initialized)
}.
Theorem seq_entry_execute t base size sp target original input n pins np mode plo phi out hdrf ctlf hw m :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> SeqCall t base size sp target original ->
  (mode<ng t)%nat -> (plo<ng t)%nat -> (phi<ng t)%nat ->
  MemRel (abiLayout t base input n pins np) m (dmem original) ->
  BranchTriple (seqEntryCode t base mode plo phi out hdrf ctlf hw) "ca_enter" true (fun d=>d=original)
    (SeqEntered t base sp mode plo phi out hdrf ctlf hw m original).
Proof.
  intros Check Params Call Mode Lo Hi Memory; unfold seqEntryCode.
  eapply triple_branch_bind; [apply label_triple|]; intros initial ->.
  eapply triple_branch_bind.
  - eapply seq_initialize_correct; eassumption.
  - intros initialized [Stored [Layout [Initialized Descriptors]]].
    assert (Base:regs initialized R8=address base).
    { rewrite (setup_stores_regs Stored) by discriminate; exact (seq_call_base _ _ _ _ _ _ Call). }
    eapply triple_branch_bind.
    + exact (@seq_globals_correct (seqLayout t base out hdrf ctlf hw) (seqMem0 m out hdrf ctlf hw)
        mode plo phi initialized Layout Initialized Descriptors Mode Lo Hi Base).
    + intros written [-> [Globals GlobalDescriptors]].
      eapply branch_weaken; [intros d Same; exact Same| |apply setup_enter_correct].
      intros ready ->.
      destruct (setup_enter_fields (seqGlobalsState (seqLayout t base out hdrf ctlf hw) mode plo phi initialized))
        as [Table [Fuel [Bytes [Vectors Registers]]]].
      destruct (seq_globals_fields (seqLayout t base out hdrf ctlf hw) mode plo phi initialized) as [GlobalRegs GlobalVectors].
      constructor.
      * rewrite Table,GlobalRegs by discriminate; apply (setup_stores_regs Stored); discriminate.
      * exact Fuel.
      * intros r A D I; rewrite Registers by assumption; rewrite GlobalRegs by assumption; apply (setup_stores_regs Stored),A.
      * rewrite Vectors,GlobalVectors; exact (setup_stores_zmms Stored).
      * exact Layout.
      * rewrite Bytes; unfold seqMem,seqGlobalsMem in *.
        rewrite (setup_stores_regs Stored (r:=RSI) ltac:(discriminate)),(setup_stores_regs Stored (r:=RDX) ltac:(discriminate)) in Globals.
        exact Globals.
      * rewrite Bytes; exact GlobalDescriptors.
      * rewrite Bytes; eapply memory_on_trans with (b:=dmem initialized).
        -- rewrite (setup_stores_memory Stored); eapply seq_initialize_caller_frame; eassumption.
        -- eapply seq_globals_caller_frame; eassumption.
      * exists initialized; split; [exact Stored|reflexivity].
Qed.
Print Assumptions seq_entry_execute.
End AguaLAbiSequentialExecute.
