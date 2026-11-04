(** The upstream external input conditions discharge save-code ownership
    and preserve the table, original return address and later PUSH slots. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64MemoryOwnership X64Frames
  AguaLCompilerLeaf AguaLCompileProgram AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLEntryArgumentLayout AguaLEntryIncomingABI
  AguaLExternalReadFrames AguaLTrampolineSaved AguaLTrampolineInput AguaLTrampolineSave AguaLTrampolineSaveMemory AguaLTrampolineSavePhysical
  AguaLTrampolinePush AguaLTrampolinePushMemory.
Import X64Words X64 X64Hoare X64MemoryOwnership X64Frames
  AguaLCompilerLeaf AguaLCompileProgram AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLEntryArgumentLayout AguaLEntryIncomingABI
  AguaLExternalReadFrames AguaLTrampolineSaved AguaLTrampolineInput AguaLTrampolineSave AguaLTrampolineSaveMemory AguaLTrampolineSavePhysical
  AguaLTrampolinePush AguaLTrampolinePushMemory.
Set Implicit Arguments.
Module AguaLTrampolineSaveInput.
Theorem input_save_code G np vs sp target d : np=entryArguments G -> TrampolineInput G vs sp target d ->
  Triple (saveCode (layoutTable G) np) (fun u=>u=d) (fun u=>u=saveState (layoutTable G) np d).
Proof.
  intros Count Input; assert (Owned:forall j,(j<4)%nat -> exists old,
    load 8 (dmem d) (addr d (slot RDI (saveOffset (layoutTable G) np+8*Z.of_nat j)))=Some old).
  { intros j J; rewrite (@save_address G np d j Count (input_table Input)),address_offset; apply input_save_owned with (vs:=vs) (sp:=sp) (target:=target); assumption. }
  apply save_correct.
  - pose proof (Owned 0 ltac:(lia)) as O; cbn [Z.of_nat] in O; rewrite Z.mul_0_r,Z.add_0_r in O; exact O.
  - exact (Owned 1 ltac:(lia)).
  - exact (Owned 2 ltac:(lia)).
  - exact (Owned 3 ltac:(lia)).
Qed.
Theorem input_save_top G np vs sp target d : LayoutOk G -> np=entryArguments G -> TrampolineInput G vs sp target d ->
  load 8 (dmem (saveState (layoutTable G) np d)) (address (tableAddress G))=Some (U (address (stackHigh G))).
Proof.
  intros L Count Input; rewrite (@external_table_load G (fun _=>False) (region (address (tableEnd G)) 32) d (saveState (layoutTable G) np d) (tableAddress G)); [exact (input_top Input)|exact L| | |].
  - apply external_block_addresses; [apply (input_external_saves Input)|exact (input_save_fit Input)].
  - apply save_physical_frame; [exact Count|exact (input_table Input)].
  - intros b B; unfold InTable,tableEnd,globalStart,resultStart,descriptorEnd; lia.
Qed.
Theorem input_save_args G np vs sp target d : LayoutOk G -> np=entryArguments G -> TrampolineInput G vs sp target d ->
  WordsAt (dmem (saveState (layoutTable G) np d)) (argumentStart G) vs.
Proof.
  intros L Count Input j J; rewrite (@external_table_load G (fun _=>False) (region (address (tableEnd G)) 32) d (saveState (layoutTable G) np d) (argumentStart G+8*j)); [apply (input_args Input),J|exact L| | |].
  - apply external_block_addresses; [apply (input_external_saves Input)|exact (input_save_fit Input)].
  - apply save_physical_frame; [exact Count|exact (input_table Input)].
  - intros b B; apply entry_argument_cell; [rewrite <-(input_count Input); exact J|exact B].
Qed.
Theorem input_save_return G np vs sp target d : np=entryArguments G -> TrampolineInput G vs sp target d ->
  load 8 (dmem (saveState (layoutTable G) np d)) (address sp)=Some (U target).
Proof.
  intros Count Input; rewrite (@external_interval_load (fun _=>False) d (saveState (layoutTable G) np d) (tableEnd G) 32 sp);
    [exact (input_return Input)|apply save_physical_frame; [exact Count|exact (input_table Input)]|
      exact (input_save_fit Input)|exact (input_stack_fit Input)|].
  pose proof (input_save_separation Input); lia.
Qed.
Theorem input_saved_push_owned G np vs sp target d : TrampolineInput G vs sp target d -> PushOwned (saveState (layoutTable G) np d).
Proof.
  intro Input; eapply push_owned_external with (sp:=sp); [exact (input_stack Input)|exact (input_stack_room Input)|].
  intros x X; apply (save_ownership (layoutTable G) np d); exact (proj1 (input_caller Input (x:=x) ltac:(lia))).
Qed.
Print Assumptions input_save_code.
Print Assumptions input_save_return.
End AguaLTrampolineSaveInput.
