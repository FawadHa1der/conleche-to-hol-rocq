(** Concrete sufficient-stack entry: derive stack ownership, the limit
    load, exact frame geometry and the parameter initialization contract
    from MemRel and Incoming ABI metadata, through actual prologue code. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLCompilerLeaf AguaLCompileContext AguaLHeapView
  AguaLCompileFunction AguaLFunctionPrologue AguaLFunctionAllocation AguaLStackCheckOwnership AguaLMachineLocals AguaLCalleeEntry AguaLParameterEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLStatementPost AguaLPhysicalEpilogue AguaLPhysicalPrologueGeometry.
Import X64Words X64 X64Hoare X64RegFrame AguaLCompilerLeaf AguaLCompileContext AguaLHeapView
  AguaLCompileFunction AguaLFunctionPrologue AguaLFunctionAllocation AguaLStackCheckOwnership AguaLMachineLocals AguaLCalleeEntry AguaLParameterEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLStatementPost AguaLPhysicalEpilogue AguaLPhysicalPrologueGeometry.
Set Implicit Arguments.
Module AguaLPhysicalPrologue.
Record PhysicalPrologueResult G c fd m vs d u : Prop := {
  pp_registers : RegValue prologueRegisters d u RSP (frameBase fd (regs d RSP));
  pp_memory : MemRel G m (dmem u);
  pp_parameters : ParameterEntryPre c fd (machineSource m c u) u vs;
  pp_bounds : FrameBounds G u (physicalFunctionFrame fd);
  pp_top : frameTop u (physicalFunctionFrame fd)=frameTop d 0
}.
Theorem physical_prologue G c stacks f fd m d vs : LayoutOk G -> MemRel G m (dmem d) ->
  U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d 0 -> CalleeEntry c fd vs d ->
  (requiredStack c stacks f fd<=U (regs d RSP)-Z.of_nat (stackLow G))%Z ->
  Triple (functionPrologue c stacks f fd) (fun u=>u=d) (fun u=>PhysicalPrologueResult G c fd m vs d u).
Proof.
  intros L Memory R Bounds Entry Room.
  assert (Limit:load 8 (dmem d) (addr d (slot R15 8))=Some (U (address (stackLow G)))).
  { change (load 8 (dmem d) (descriptor d 8)=Some (U (address (stackLow G)))); rewrite (@descriptor_table_cell G d 8 R); exact (mem_limit Memory). }
  assert (Lower:(U (address (stackLow G))<=U (regs d RSP))%Z).
  { rewrite (stack_low_value L); unfold FrameBounds in Bounds; pose proof (U_range (regs d RSP)); lia. }
  assert (Upper:(U (regs d RSP)<=U (address (stackHigh G)))%Z).
  { rewrite address_value by exact (layout_stack_end L); unfold FrameBounds,frameTop in Bounds; pose proof (U_range (regs d RSP)); lia. }
  pose proof (@functionPrologue_stack c stacks f fd m d (address (stackLow G)) (address (stackHigh G))
    (ce_nlocals Entry) (ce_allocation Entry) (ce_results Entry) (@physical_stack_owned G m d L Memory) Lower Upper
    ltac:(rewrite (stack_low_value L); exact Room) Limit) as Correct.
  eapply triple_weaken; [intros u Eq; exact Eq| |exact Correct].
  intros u [Registers [Locals Reserve]].
  destruct (@physical_prologue_bounds G c stacks f fd d u Bounds Room (rv_value Registers)) as [NewBounds Top].
  constructor.
  - exact Registers.
  - rewrite (rf_memory (rv_frame Registers)); exact Memory.
  - eapply callee_after_prologue; [exact Entry|exact Registers|exact Locals|].
    intro Framed; pose proof (@required_frame c stacks f fd Framed); lia.
  - exact NewBounds.
  - exact Top.
Qed.
Print Assumptions physical_prologue.
End AguaLPhysicalPrologue.
