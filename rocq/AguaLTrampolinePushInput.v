(** Compose external table saves with the three PUSHes. Both saved areas,
    all argument cells and the stack-top table word are now established. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64CallHoare AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLExternalMemory AguaLExternalReadFrames AguaLEntryArgumentLayout AguaLEntryIncomingABI
  AguaLTrampolineSaved AguaLTrampolineInput AguaLTrampolineSave AguaLTrampolineSaveMemory AguaLTrampolineSavePhysical AguaLTrampolineSaveInput
  AguaLTrampolinePush AguaLTrampolinePushMemory AguaLTrampolinePushPhysical.
Import ListNotations X64Words X64 X64Frames X64RegFrame X64CallHoare AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLExternalMemory AguaLExternalReadFrames AguaLEntryArgumentLayout AguaLEntryIncomingABI
  AguaLTrampolineSaved AguaLTrampolineInput AguaLTrampolineSave AguaLTrampolineSaveMemory AguaLTrampolineSavePhysical AguaLTrampolineSaveInput
  AguaLTrampolinePush AguaLTrampolinePushMemory AguaLTrampolinePushPhysical.
Set Implicit Arguments.
Module AguaLTrampolinePushInput.
Definition savedPushed G np d := pushedState (saveState (layoutTable G) np d).
Lemma saved_pushed_other G np d r : r<>RSP -> regs (savedPushed G np d) r=regs d r.
Proof. intro Other; unfold savedPushed,pushedState,pushTwo,pushOne; rewrite !call_register by exact Other; apply save_registers. Qed.
Lemma saved_pushed_stack G np d sp : U (regs d RSP)=Z.of_nat sp -> (24<=sp)%nat ->
  regs (savedPushed G np d) RSP=address (sp-24).
Proof.
  intros SP Room; pose proof (@push_coordinates (saveState (layoutTable G) np d) sp SP Room) as [_ [_ [_ Value]]].
  rewrite <-(W_U (regs (savedPushed G np d) RSP)); unfold savedPushed; rewrite Value.
  unfold address; f_equal; rewrite Nat2Z.inj_sub by exact Room; reflexivity.
Qed.
Lemma input_push_block G vs sp target d : TrampolineInput G vs sp target d -> ExternalBlock G (sp-24)%nat 24.
Proof. intros Input x X; apply (input_external_stack Input (x:=x)); lia. Qed.
Theorem input_push_top G np vs sp target d : LayoutOk G -> np=entryArguments G -> TrampolineInput G vs sp target d ->
  load 8 (dmem (savedPushed G np d)) (address (tableAddress G))=Some (U (address (stackHigh G))).
Proof.
  intros L Count Input; unfold savedPushed; rewrite (@external_table_load G (oneReg RSP) (region (address (sp-24)) 24)
    (saveState (layoutTable G) np d) (pushedState (saveState (layoutTable G) np d)) (tableAddress G));
    [apply input_save_top with (vs:=vs) (sp:=sp) (target:=target); assumption|exact L| | |].
  - apply external_block_addresses; [exact (@input_push_block G vs sp target d Input)|pose proof (input_stack_fit Input); pose proof (input_stack_room Input); lia].
  - apply push_physical_frame; [exact (input_stack Input)|exact (input_stack_room Input)].
  - intros b B; unfold InTable,tableEnd,globalStart,resultStart,descriptorEnd; lia.
Qed.
Theorem input_push_args G np vs sp target d : LayoutOk G -> np=entryArguments G -> TrampolineInput G vs sp target d ->
  WordsAt (dmem (savedPushed G np d)) (argumentStart G) vs.
Proof.
  intros L Count Input j J; unfold savedPushed; rewrite (@external_table_load G (oneReg RSP) (region (address (sp-24)) 24)
    (saveState (layoutTable G) np d) (pushedState (saveState (layoutTable G) np d)) (argumentStart G+8*j));
    [exact (@input_save_args G np vs sp target d L Count Input j J)|exact L| | |].
  - apply external_block_addresses; [exact (@input_push_block G vs sp target d Input)|pose proof (input_stack_fit Input); pose proof (input_stack_room Input); lia].
  - apply push_physical_frame; [exact (input_stack Input)|exact (input_stack_room Input)].
  - intros b B; apply entry_argument_cell; [rewrite <-(input_count Input); exact J|exact B].
Qed.
Theorem input_push_saves G np vs sp target d : np=entryArguments G -> TrampolineInput G vs sp target d ->
  TrampolineSaved G sp d target (dmem (savedPushed G np d)).
Proof.
  intros Count Input; unfold savedPushed; constructor.
  - pose proof (@pushed_stack_words (saveState (layoutTable G) np d) sp target (input_stack Input) (input_stack_room Input)
      (@input_save_return G np vs sp target d Count Input)) as Words.
    change (WordsAt (dmem (pushedState (saveState (layoutTable G) np d))) (sp-24) [regs d RDI;regs d R14;regs d RBP;target]) in Words.
    assert (Pointer:regs d RDI=address (tableAddress G)).
    { rewrite <-(W_U (regs d RDI)),(input_table Input); reflexivity. }
    rewrite Pointer in Words; exact Words.
  - intros j J; change (j<4)%nat in J.
    rewrite (@external_interval_load (oneReg RSP) (saveState (layoutTable G) np d) (pushedState (saveState (layoutTable G) np d))
      (sp-24) 24 (tableEnd G+8*j)).
    + exact (@save_table_values G np d Count (input_table Input) j J).
    + apply push_physical_frame; [exact (input_stack Input)|exact (input_stack_room Input)].
    + pose proof (input_stack_fit Input); pose proof (input_stack_room Input); lia.
    + pose proof (input_save_fit Input); lia.
    + pose proof (input_save_separation Input); pose proof (input_stack_room Input); lia.
Qed.
Theorem input_push_memory G np vs sp target d m : LayoutOk G -> MemRel G m (dmem d) ->
  np=entryArguments G -> TrampolineInput G vs sp target d -> MemRel G m (dmem (savedPushed G np d)).
Proof.
  intros L Memory Count Input; unfold savedPushed; eapply push_physical_memory with (sp:=sp);
    [exact L| |exact (input_stack Input)|exact (input_stack_room Input)|exact (@input_push_block G vs sp target d Input)|pose proof (input_stack_fit Input); lia].
  exact (proj1 (@save_physical_memory G np m d L Memory Count (input_table Input) (input_external_saves Input) (input_save_fit Input))).
Qed.
Print Assumptions input_push_saves.
Print Assumptions input_push_memory.
End AguaLTrampolinePushInput.
