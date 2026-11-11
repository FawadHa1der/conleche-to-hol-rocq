(** Preserve external bytes through the actual save stores, three pushes,
    stack switch and argument loads. The exclusion conditions are exactly
    the two concrete write intervals; the driver's saved words lie outside. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64Frames X64FullFrame
  AguaL AguaLCompileContext AguaLGenContract AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLEntryArgumentLayout AguaLEntryIncomingABI AguaLEntryLoad AguaLTrampolineInput
  AguaLTrampolineSaved AguaLTrampolineSave AguaLTrampolineSaveMemory AguaLTrampolineSavePhysical
  AguaLTrampolinePush AguaLTrampolinePushPhysical AguaLTrampolinePushInput
  AguaLTrampolineSetupInput AguaLTrampolineParts AguaLTrampolineEntering AguaLExternalMask.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64Frames X64FullFrame
  AguaLCompileContext AguaLGenContract AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLEntryArgumentLayout AguaLEntryIncomingABI AguaLEntryLoad AguaLTrampolineInput
  AguaLTrampolineSaved AguaLTrampolineSave AguaLTrampolineSaveMemory AguaLTrampolineSavePhysical
  AguaLTrampolinePush AguaLTrampolinePushPhysical AguaLTrampolinePushInput
  AguaLTrampolineSetupInput AguaLTrampolineParts AguaLTrampolineEntering AguaLExternalMask.
Set Implicit Arguments.
Module AguaLTrampolineEnteringFrame.
Definition OutsideEntry G sp (P:word->Prop) := forall q,P q ->
  ~region (address (tableEnd G)) 32 q /\ ~region (address (sp-24)) 24 q.
Theorem setup_input_mask G np vs sp target d P : np=entryArguments G ->
  TrampolineInput G vs sp target d -> OutsideEntry G sp P ->
  MemoryOn P (dmem d) (dmem (setupInput G np d)).
Proof.
  intros Count Input Outside; rewrite setup_input_memory; unfold savedPushed.
  eapply memory_on_trans with (b:=dmem (saveState (layoutTable G) np d)).
  - eapply memory_on_full_frame; [intros q Q; exact (proj1 (Outside q Q))| |apply save_ownership].
    apply save_physical_frame; [exact Count|exact (input_table Input)].
  - eapply memory_on_full_frame; [intros q Q; exact (proj2 (Outside q Q))| |apply push_ownership].
    apply push_physical_frame; [exact (input_stack Input)|exact (input_stack_room Input)].
Qed.
Local Opaque setupInput.
Theorem entering_correct_frame G fd vs sp target original m P : LayoutOk G ->
  AguaL.nparams fd=entryArguments G -> TrampolineInput G vs sp target original -> MemRel G m (dmem original) ->
  OutsideEntry G sp P ->
  Triple (enteringCode (layoutTable G) (AguaL.nparams fd)) (fun d=>d=original)
    (fun d=>Entered G fd vs sp original target m d /\ MemoryOn P (dmem original) (dmem d)).
Proof.
  intros L Arity Input Memory Outside.
  assert (Count:List.length vs=AguaL.nparams fd) by (rewrite Arity; exact (input_count Input)).
  unfold enteringCode; rewrite !app_assoc.
  change (Triple (setupPrefix G (AguaL.nparams fd)++entryLoad (layoutTable G) (AguaL.nparams fd))
    (fun d=>d=original) (fun d=>Entered G fd vs sp original target m d /\ MemoryOn P (dmem original) (dmem d))).
  eapply triple_bind; [eapply setup_input_code; eassumption|]. intros d ->.
  destruct (@setup_input_preserves G (AguaL.nparams fd) vs sp target original m L Arity Input Memory) as [Mem [Saved Args]].
  destruct (@setup_input_values G (AguaL.nparams fd) vs sp target original Input) as [BP [Table [Fuel [Stack Pointer]]]].
  eapply triple_weaken; [intros d E; exact E| |eapply entry_load_correct with (vs:=vs)].
  - intros d [Frame Ready]; split.
    + constructor.
      * rewrite (rf_memory Frame); exact Mem.
      * rewrite (rf_memory Frame); exact Saved.
      * rewrite (rf_regs Frame RBP); [exact BP|cbn [argRegs In]; intuition discriminate].
      * rewrite (rf_regs Frame R15); [exact Table|cbn [argRegs In]; intuition discriminate].
      * rewrite (rf_regs Frame R14); [exact Fuel|cbn [argRegs In]; intuition discriminate].
      * rewrite (rf_regs Frame RSP); [exact Stack|cbn [argRegs In]; intuition discriminate].
      * exact Ready.
    + rewrite (rf_memory Frame); eapply setup_input_mask; eassumption.
  - exact Count.
  - rewrite Table; apply address_value; pose proof (layout_table_end L); unfold tableEnd,globalStart,resultStart,descriptorEnd in *; lia.
  - exact Args.
  - intros _; exact Pointer.
Qed.
Print Assumptions entering_correct_frame.
End AguaLTrampolineEnteringFrame.
