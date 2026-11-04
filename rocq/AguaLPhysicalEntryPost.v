(** Prologue preservation composes with body return/error posts across the
    change of RSP and frame size. No caller memory or RET target is assumed
    to survive: these facts come from the concrete prologue register frame. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64RegFrame AguaL AguaLFunctionPrologue AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalEpilogue AguaLPhysicalPrologue AguaLFunctionReturnContract.
Import X64Words X64 X64RegFrame AguaLFunctionPrologue AguaLProtectedMemory AguaLStatementPost
  AguaLPhysicalEpilogue AguaLPhysicalPrologue AguaLFunctionReturnContract.
Set Implicit Arguments.
Module AguaLPhysicalEntryPost.
Theorem prologue_tpost G c fd m vs d u v : PhysicalPrologueResult G c fd m vs d u ->
  TPost G (physicalFunctionFrame fd) u v -> TPost G 0 d v.
Proof.
  intros Entry Returned; pose proof (rv_frame (pp_registers Entry)) as Frame; constructor.
  - rewrite (tp_stack Returned),(pp_top Entry); reflexivity.
  - rewrite (tp_caller Returned); apply (rf_regs Frame); unfold prologueRegisters,regUnion,oneReg; intuition discriminate.
  - rewrite (tp_table Returned); apply (rf_regs Frame); unfold prologueRegisters,regUnion,oneReg; intuition discriminate.
  - pose proof (tp_fuel Returned) as Fuel; rewrite (rf_regs Frame R14) in Fuel;
      [exact Fuel|unfold prologueRegisters,regUnion,oneReg; intuition discriminate].
  - pose proof (tp_memory Returned) as Memory; rewrite (pp_top Entry),(rf_memory Frame) in Memory; exact Memory.
Qed.
Theorem prologue_gpost G c fd m vs d u v : PhysicalPrologueResult G c fd m vs d u ->
  GPost G (frameTop u (physicalFunctionFrame fd)) u v -> GPost G (frameTop d 0) d v.
Proof.
  intros Entry Failed; pose proof (rv_frame (pp_registers Entry)) as Frame; constructor.
  - rewrite (gp_caller Failed); apply (rf_regs Frame); unfold prologueRegisters,regUnion,oneReg; intuition discriminate.
  - pose proof (gp_memory Failed) as Memory; rewrite (pp_top Entry),(rf_memory Frame) in Memory; exact Memory.
Qed.
Theorem function_exit_after_prologue G c fd m vs d u R prog h target K : PhysicalPrologueResult G c fd m vs d u ->
  @FunctionExitConts G c 0 d R prog h target K -> FunctionExitConts G c (physicalFunctionFrame fd) u R h target K.
Proof.
  intros Entry Conts; constructor.
  - intros signal l' v Run Memory Returned Values; eapply function_return_success; [exact Conts|exact Run|exact Memory| |exact Values].
    eapply prologue_tpost; [exact Entry|exact Returned].
  - intros e v Run Plain Failed; eapply function_return_error; [exact Conts|exact Run|exact Plain|].
    eapply prologue_gpost; [exact Entry|exact Failed].
  - intros value v Run Failed Value; eapply function_return_abort; [exact Conts|exact Run| |exact Value].
    eapply prologue_gpost; [exact Entry|exact Failed].
  - intros v Failed; eapply function_return_exhausted; [exact Conts|].
    eapply prologue_gpost; [exact Entry|exact Failed].
Qed.
Print Assumptions function_exit_after_prologue.
End AguaLPhysicalEntryPost.
