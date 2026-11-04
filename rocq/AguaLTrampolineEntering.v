(** The complete pre-fuel entry prefix, including the actual optional
    register argument loads. Its contract contains only concrete machine
    state and source-memory facts, and preserves the external caller saves. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLCompileContext AguaLGenContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLEntryArgumentLayout AguaLEntryIncomingABI AguaLEntryLoad
  AguaLTrampolineInput AguaLTrampolineSaved AguaLTrampolineSetupInput AguaLTrampolineParts.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLCompileContext AguaLGenContract
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLEntryArgumentLayout AguaLEntryIncomingABI AguaLEntryLoad
  AguaLTrampolineInput AguaLTrampolineSaved AguaLTrampolineSetupInput AguaLTrampolineParts.
Set Implicit Arguments.
Module AguaLTrampolineEntering.
Local Opaque setupInput.
Record Entered G fd vs sp original target m d : Prop := {
  entered_memory : MemRel G m (dmem d);
  entered_saved : TrampolineSaved G sp original target (dmem d);
  entered_base : regs d RBP=address (sp-24);
  entered_table : regs d R15=address (tableAddress G);
  entered_fuel : regs d R14=regs original RSI;
  entered_stack : regs d RSP=address (stackHigh G);
  entered_args : EntryArgsReady G fd vs d
}.
Theorem entering_correct G fd vs sp target original m : LayoutOk G ->
  AguaL.nparams fd=entryArguments G -> TrampolineInput G vs sp target original -> MemRel G m (dmem original) ->
  Triple (enteringCode (layoutTable G) (AguaL.nparams fd)) (fun d=>d=original)
    (Entered G fd vs sp original target m).
Proof.
  intros L Arity Input Memory.
  assert (Count:List.length vs=AguaL.nparams fd) by (rewrite Arity; exact (input_count Input)).
  unfold enteringCode; rewrite !app_assoc.
  change (Triple (setupPrefix G (AguaL.nparams fd)++entryLoad (layoutTable G) (AguaL.nparams fd))
    (fun d=>d=original) (Entered G fd vs sp original target m)).
  eapply triple_bind; [eapply setup_input_code; eassumption|]. intros d ->.
  destruct (@setup_input_preserves G (AguaL.nparams fd) vs sp target original m L Arity Input Memory) as [Mem [Saved Args]].
  destruct (@setup_input_values G (AguaL.nparams fd) vs sp target original Input) as [BP [Table [Fuel [Stack Pointer]]]].
  eapply triple_weaken; [intros d E; exact E| |eapply entry_load_correct with (vs:=vs)].
  - intros d [Frame Ready]; constructor.
    + rewrite (rf_memory Frame); exact Mem.
    + rewrite (rf_memory Frame); exact Saved.
    + rewrite (rf_regs Frame RBP); [exact BP|cbn [argRegs In]; intuition discriminate].
    + rewrite (rf_regs Frame R15); [exact Table|cbn [argRegs In]; intuition discriminate].
    + rewrite (rf_regs Frame R14); [exact Fuel|cbn [argRegs In]; intuition discriminate].
    + rewrite (rf_regs Frame RSP); [exact Stack|cbn [argRegs In]; intuition discriminate].
    + exact Ready.
  - exact Count.
  - rewrite Table; apply address_value; pose proof (layout_table_end L); unfold tableEnd,globalStart,resultStart,descriptorEnd in *; lia.
  - exact Args.
  - intros _; exact Pointer.
Qed.
Print Assumptions entering_correct.
End AguaLTrampolineEntering.
