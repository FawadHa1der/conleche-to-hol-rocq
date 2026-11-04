(** Every actual compileFunction path with sufficient selected stack space
    for a call-free function: label, prologue, ABI initialization, complete
    body, default/explicit results and RET to the incoming memory target.
    Caller ABI/layout construction and insufficient-stack handling remain
    explicit subsequent composition obligations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare X64RegFrame
  AguaL AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLFunctionPrologue AguaLStackCheckOwnership
  AguaLTable AguaLCompilerWF AguaLDeclaredHeap AguaLInitialFlow AguaLMachineLocals AguaLWFCalleeEntry AguaLFullFunctionEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalPrologue AguaLPhysicalEntryPost AguaLPhysicalEpilogue AguaLFunctionReturnContract AguaLNoCallInitializedFunction.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare X64RegFrame
  AguaLAllocationUses AguaLCompileContext AguaLCompileFunction AguaLFunctionPrologue AguaLStackCheckOwnership
  AguaLTable AguaLCompilerWF AguaLDeclaredHeap AguaLInitialFlow AguaLMachineLocals AguaLWFCalleeEntry AguaLFullFunctionEntry
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalPrologue AguaLPhysicalEntryPost AguaLPhysicalEpilogue AguaLFunctionReturnContract AguaLNoCallInitializedFunction.
Set Implicit Arguments.
Module AguaLNoCallFunction.
Theorem no_call_function G results stacks f fd p fuel m d vs target :
  let c:=functionContext (projectTable (layoutTable G)) (nres (layoutTable G)) results stacks f fd in
  stmtCalls (AguaL.body fd)=false -> functionWF p (layoutTable G) fd=true ->
  LayoutOk G -> MemRel G m (dmem d) -> DeclaredHeap (layoutTable G) m ->
  MinimumTable (layoutTable G) (AguaL.State m (AguaL.localsInit vs)) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  FrameBounds G d 0 -> List.length vs=AguaL.nparams fd -> IncomingABI fd vs d ->
  (requiredStack c stacks f fd<=U (regs d RSP)-Z.of_nat (stackLow G))%Z ->
  (U (regs d R14)<Z.of_nat fuel)%Z -> load 8 (dmem d) (regs d RSP)=Some (U target) ->
  forall prog (h:Host prog) k K,
  Segment prog k (compileFunction (projectTable (layoutTable G)) (nres (layoutTable G)) results stacks f fd) ->
  FunctionExitConts G c 0 d (AguaL.exec p fuel (AguaL.body fd) (AguaL.State m (AguaL.localsInit vs))) h target K ->
  Eventually (hostExecutable h) K (State d (addrOf h k)).
Proof.
  intros c Calls WF L Memory Domain Minimum R Bounds Count ABI Room Counter Return prog h k K Code Conts.
  pose proof (@functionWF_callee_entry (layoutTable G) p results stacks f fd d vs WF Count ABI) as Entry.
  pose proof (@physical_prologue G c stacks f fd m d vs L Memory R Bounds Entry Room) as Prologue.
  assert (Prefix:Triple ([Label (functionLabel f)]++functionPrologue c stacks f fd) (fun u=>u=d)
    (fun u=>PhysicalPrologueResult G c fd m vs d u)).
  { eapply triple_app; [apply label_triple|exact Prologue]. }
  assert (Codes:Segment prog k (([Label (functionLabel f)]++functionPrologue c stacks f fd)++
    (AguaLFunctionEntry.AguaLFunctionEntry.functionBody c fd++functionEpilogue fd))).
  { unfold compileFunction in Code; change (Segment prog k ([Label (functionLabel f)]++functionPrologue c stacks f fd++
      AguaLFunctionEntry.AguaLFunctionEntry.functionBody c fd++functionEpilogue fd)) in Code.
    rewrite <-!app_assoc; exact Code. }
  eapply (Prefix prog h k d K); [eapply segment_app_left; exact Codes|reflexivity|].
  intros u After; pose proof (rv_frame (pp_registers After)) as Frame.
  eapply (@no_call_initialized_function G results stacks f fd p fuel (machineSource m c u) u vs target Calls WF L).
  - exact (pp_memory After).
  - exact Domain.
  - exact Minimum.
  - rewrite (rf_regs Frame R15); [exact R|unfold prologueRegisters,regUnion,oneReg; intuition discriminate].
  - exact (pp_bounds After).
  - exact (pp_parameters After).
  - rewrite (rf_regs Frame R14); [exact Counter|unfold prologueRegisters,regUnion,oneReg; intuition discriminate].
  - rewrite (pp_top After),(rf_memory Frame); unfold frameTop; rewrite Nat.mul_0_r,Nat.add_0_r,address_coordinate; exact Return.
  - eapply segment_app_right; exact Codes.
  - eapply function_exit_after_prologue; [exact After|exact Conts].
Qed.
Print Assumptions no_call_function.
End AguaLNoCallFunction.
