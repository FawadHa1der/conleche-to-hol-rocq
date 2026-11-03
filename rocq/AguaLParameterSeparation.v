(** Bytewise disjointness of the new callee frame and incoming stack
    parameters, derived from ordinary non-wrapping stack addresses. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64RegFrame
  AguaL AguaLCompilerLeaf AguaLCompileContext AguaLLocalTarget AguaLLocalState AguaLCopyParameterStep
  AguaLStackOwnership AguaLFunctionAllocation AguaLFunctionTrees AguaLFunctionTierFacts.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames X64RegFrame AguaLCompilerLeaf AguaLCompileContext
  AguaLLocalTarget AguaLLocalState AguaLCopyParameterStep AguaLStackOwnership AguaLFunctionAllocation AguaLFunctionTrees AguaLFunctionTierFacts.
Set Implicit Arguments.
Module AguaLParameterSeparation.
Lemma param_offset d i : paramAddr d i=offset (regs d RSI) (8*i).
Proof.
  unfold paramAddr,slot,addr,offset; cbn [base index displacement]; rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; f_equal; ring.
Qed.
Lemma argument_byte_unsigned d count j b : (j<count)%nat -> (b<8)%nat ->
  (U (regs d RSI)+8*Z.of_nat count<=wordModulus)%Z ->
  U (offset (paramAddr d j) b)=(U (regs d RSI)+8*Z.of_nat j+Z.of_nat b)%Z.
Proof.
  intros J B Fit; rewrite param_offset,offset_add; unfold offset; rewrite U_W,Nat2Z.inj_add,Nat2Z.inj_mul.
  rewrite Z.mod_small; [ring|pose proof (U_range (regs d RSI)); lia].
Qed.
Theorem parameter_frame_separation d entrySP words count x j b :
  regs d RSP=sub entrySP (W (8*Z.of_nat words)) -> (8*Z.of_nat words<=U entrySP)%Z ->
  (U entrySP<=U (regs d RSI))%Z -> (U (regs d RSI)+8*Z.of_nat count<=wordModulus)%Z ->
  (x<words)%nat -> (j<count)%nat -> (b<8)%nat ->
  ~region (addr d (localSlot x)) 8 (offset (paramAddr d j) b).
Proof.
  intros SP Frame Below Fit X J B [a [A Eq]].
  rewrite local_slot_offset,SP,offset_add in Eq.
  pose proof (f_equal U Eq) as Values.
  rewrite (@argument_byte_unsigned d count j b J B Fit),frame_byte_unsigned in Values; try lia.
Qed.
Lemma stack_parameters_framed fd : (AguaL.nparams fd<=AguaL.nlocals fd)%nat ->
  (List.length argRegs<AguaL.nparams fd)%nat -> frameless fd=false.
Proof.
  intros Size Many; destruct (frameless fd) eqn:E; [|reflexivity].
  destruct (@frameless_locals fd E 0 ltac:(cbn [argRegs List.length] in Many; lia)) as [r R].
  rewrite (@stack_params_allocation fd Many) in R; discriminate.
Qed.
Print Assumptions parameter_frame_separation.
End AguaLParameterSeparation.
