(** Exact physical frame bounds after the real prologue, including its
    frameless selector. Stack ownership comes from MemRel; subtraction is
    shown nonwrapping from the selected requiredStack bound. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryOwnership AguaL AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees
  AguaLCompileFunction AguaLFunctionPrologue AguaLStackOwnership AguaLStackCheckOwnership
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalEpilogue.
Import X64Words X64 X64MemoryOwnership AguaLCompileContext AguaLFunctionAllocation AguaLFunctionTrees
  AguaLCompileFunction AguaLFunctionPrologue AguaLStackOwnership AguaLStackCheckOwnership
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalEpilogue.
Set Implicit Arguments.
Module AguaLPhysicalPrologueGeometry.
Lemma stack_low_value G : LayoutOk G -> U (address (stackLow G))=Z.of_nat (stackLow G).
Proof. intro L; apply address_value; pose proof (layout_stack_order L); pose proof (layout_stack_end L); lia. Qed.
Theorem physical_stack_owned G m d : LayoutOk G -> MemRel G m (dmem d) ->
  StackOwned d (address (stackLow G)) (address (stackHigh G)).
Proof.
  intros L Memory a Range; rewrite (stack_low_value L),address_value in Range by exact (layout_stack_end L).
  rewrite <-(address_coordinate a); apply (mem_stack Memory); unfold InStack.
  pose proof (U_range a); lia.
Qed.
Theorem physical_prologue_bounds G c stacks f fd d u : FrameBounds G d 0 ->
  (requiredStack c stacks f fd<=U (regs d RSP)-Z.of_nat (stackLow G))%Z ->
  regs u RSP=frameBase fd (regs d RSP) ->
  FrameBounds G u (physicalFunctionFrame fd) /\ frameTop u (physicalFunctionFrame fd)=frameTop d 0.
Proof.
  intros Bounds Room SP; unfold physicalFunctionFrame,frameBase in *; destruct (frameless fd) eqn:NoFrame.
  - unfold FrameBounds,frameTop in *; rewrite SP; split; [exact Bounds|reflexivity].
  - pose proof (@required_frame c stacks f fd NoFrame) as Need.
    pose proof (U_range (regs d RSP)) as Range.
    assert (Enough:(0<=8*Z.of_nat (functionFrame fd)<=U (regs d RSP))%Z) by lia.
    assert (New:U (regs u RSP)=(U (regs d RSP)-8*Z.of_nat (functionFrame fd))%Z).
    { rewrite SP; apply subtract_small,Enough. }
    assert (OldCoord:Z.of_nat (Z.to_nat (U (regs d RSP)))=U (regs d RSP)) by (apply Z2Nat.id; lia).
    assert (NewCoord:Z.of_nat (Z.to_nat (U (regs u RSP)))=U (regs u RSP)) by (apply Z2Nat.id,U_range).
    unfold FrameBounds,frameTop in *; split; [split|]; lia.
Qed.
Print Assumptions physical_prologue_bounds.
End AguaLPhysicalPrologueGeometry.
