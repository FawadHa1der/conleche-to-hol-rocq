(** Actual stack switching from the external input contract. The setup
    establishes the language stack, table pointer, fuel and argument base,
    while retaining the independently protected caller save words. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare AguaLGenContract AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLEntryArgumentLayout AguaLTrampolineInput AguaLTrampolineSaved AguaLTrampolineSave AguaLTrampolineSaveInput
  AguaLTrampolinePush AguaLTrampolinePushInput AguaLTrampolineSetup.
Import ListNotations X64Words X64 X64Hoare AguaLGenContract AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLEntryArgumentLayout AguaLTrampolineInput AguaLTrampolineSaved AguaLTrampolineSave AguaLTrampolineSaveInput
  AguaLTrampolinePush AguaLTrampolinePushInput AguaLTrampolineSetup.
Set Implicit Arguments.
Module AguaLTrampolineSetupInput.
Local Opaque savedPushed setupState.
Definition setupInput G np d := setupState (layoutTable G) (savedPushed G np d) (address (stackHigh G)).
Definition setupPrefix G np := saveCode (layoutTable G) np++pushCode++setupCode (layoutTable G).
Lemma setup_input_memory G np d : dmem (setupInput G np d)=dmem (savedPushed G np d).
Proof. unfold setupInput; exact (proj1 (setup_values (layoutTable G) (savedPushed G np d) (address (stackHigh G)))). Qed.
Theorem setup_input_values G np vs sp target d : TrampolineInput G vs sp target d ->
  regs (setupInput G np d) RBP=address (sp-24) /\
  regs (setupInput G np d) R15=address (tableAddress G) /\
  regs (setupInput G np d) R14=regs d RSI /\
  regs (setupInput G np d) RSP=address (stackHigh G) /\
  regs (setupInput G np d) RSI=address (argumentStart G).
Proof.
  intro Input; unfold setupInput; pose proof (setup_values (layoutTable G) (savedPushed G np d) (address (stackHigh G))) as V.
  destruct V as [_ [BP [Table [Fuel [Stack Args]]]]].
  split.
  - rewrite BP; apply saved_pushed_stack; [exact (input_stack Input)|exact (input_stack_room Input)].
  - split.
    + rewrite Table,saved_pushed_other by discriminate; rewrite <-(W_U (regs d RDI)),(input_table Input); reflexivity.
    + split; [rewrite Fuel,saved_pushed_other by discriminate; reflexivity|split; [exact Stack|]].
      rewrite Args,saved_pushed_other by discriminate;
      rewrite (input_table Input); unfold address; f_equal; symmetry; apply argument_start_offset.
Qed.
Theorem setup_input_code G np vs sp target d : LayoutOk G -> np=entryArguments G -> TrampolineInput G vs sp target d ->
  Triple (setupPrefix G np) (fun u=>u=d) (fun u=>u=setupInput G np d).
Proof.
  intros L Count Input; unfold setupPrefix; eapply triple_bind; [eapply input_save_code; eassumption|]. intros u ->.
  eapply triple_bind; [apply push_correct; eapply input_saved_push_owned; eassumption|]. intros u ->.
  apply setup_correct.
  assert (Pointer:regs (savedPushed G np d) RDI=address (tableAddress G)).
  { rewrite saved_pushed_other by discriminate; rewrite <-(W_U (regs d RDI)),(input_table Input); reflexivity. }
  change (load 8 (dmem (savedPushed G np d)) (regs (savedPushed G np d) RDI)=Some (U (address (stackHigh G)))).
  rewrite Pointer; eapply input_push_top; eassumption.
Qed.
Theorem setup_input_preserves G np vs sp target d m : LayoutOk G -> np=entryArguments G ->
  TrampolineInput G vs sp target d -> MemRel G m (dmem d) ->
  MemRel G m (dmem (setupInput G np d)) /\
  TrampolineSaved G sp d target (dmem (setupInput G np d)) /\
  WordsAt (dmem (setupInput G np d)) (argumentStart G) vs.
Proof.
  intros L Count Input Memory; rewrite setup_input_memory; split.
  - eapply input_push_memory; eassumption.
  - split; [eapply input_push_saves|eapply input_push_args]; eassumption.
Qed.
Print Assumptions setup_input_code.
Print Assumptions setup_input_preserves.
End AguaLTrampolineSetupInput.
