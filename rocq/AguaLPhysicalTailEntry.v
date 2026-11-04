(** The reused return word and unchecked-callee space follow from the real
    physical caller frame and its checked-prologue allowance. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64LoadRange
  AguaLCompileContext AguaLFunctionTrees AguaLCompileFunction AguaLFunctionAllocation
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalReturnAddress
  AguaLCallAllowance AguaLNoCallFunctionComplete.
Import X64Words X64 X64Memory X64MemoryOwnership X64LoadRange
  AguaLCompileContext AguaLFunctionTrees AguaLCompileFunction AguaLFunctionAllocation
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalFrame AguaLProtectedMemory AguaLStatementPost AguaLPhysicalReturnAddress
  AguaLCallAllowance AguaLNoCallFunctionComplete.
Set Implicit Arguments.
Module AguaLPhysicalTailEntry.
Theorem physical_return_word G m d F : MemRel G m (dmem d) -> FrameBounds G d F ->
  exists target,load 8 (dmem d) (address (frameTop d F))=Some (U target).
Proof.
  intros Memory Bounds; assert (Owned:exists value,load 8 (dmem d) (address (frameTop d F))=Some value).
  { apply load_owned; intros b Byte; rewrite address_offset; apply (mem_stack Memory),frame_return_stack; assumption. }
  destruct Owned as [value Read]; exists (W value); rewrite (@load_word_range _ _ _ Read); exact Read.
Qed.
Theorem tail_entry_unchecked G caller callee stacks f fd d entry F : LayoutOk G -> FrameBounds G d F ->
  CallAllowance G caller d -> (stackOf stacks f<=stackNeed caller)%nat ->
  regs entry RSP=address (frameTop d F) -> UncheckedSpace G callee stacks f fd entry.
Proof.
  intros L Bounds Space Need Stack Framed Unchecked.
  pose proof (@unchecked_stack_value callee stacks f (functionFrame fd) Unchecked) as Value; rewrite Value in Need.
  assert (TopBound:(Z.of_nat (frameTop d F)<wordModulus)%Z).
  { pose proof (@frame_return_bound G d F 0 L Bounds ltac:(lia)); rewrite Nat.add_0_r in H; exact H. }
  rewrite Stack,address_value by exact TopBound.
  unfold CallAllowance,frameTop in *; pose proof (U_range (regs d RSP)); lia.
Qed.
Print Assumptions physical_return_word.
Print Assumptions tail_entry_unchecked.
End AguaLPhysicalTailEntry.
