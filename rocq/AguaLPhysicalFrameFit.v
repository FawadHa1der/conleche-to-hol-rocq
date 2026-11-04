(** Exact zero-temporary and unallocated-slot frame geometry. These rules
    admit upstream frameless leaves without requiring nl <= physical F. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames AguaLCompilerLeaf AguaLTemps AguaLArithmetic
  AguaLCompileContext AguaLLocalTarget AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation AguaLPhysicalFrame
  AguaLProtectedMemory AguaLStatementPost AguaLTemporaryFit.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames AguaLCompilerLeaf AguaLTemps AguaLArithmetic
  AguaLCompileContext AguaLLocalTarget AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalSeparation AguaLPhysicalFrame
  AguaLProtectedMemory AguaLStatementPost AguaLTemporaryFit.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLPhysicalFrameFit.
Lemma fit_temporary_stack G d F nl first count : LayoutOk G -> FrameBounds G d F -> TmpFit nl F first count ->
  StackAddresses G (tempRegion (regs d RSP) nl first count).
Proof.
  intros L B [Zero|Fit].
  - subst count; intros q Q; exfalso; exact (@temp_zero (regs d RSP) nl first q Q).
  - eapply temporary_stack_addresses; eauto.
Qed.
Lemma fit_temporary_writable G d F nl first count : LayoutOk G -> FrameBounds G d F -> TmpFit nl F first count ->
  forall q,tempRegion (regs d RSP) nl first count q -> WritableAddress G (frameTop d F) q.
Proof.
  intros L B [Zero|Fit].
  - subst count; intros q Q; exfalso; exact (@temp_zero (regs d RSP) nl first q Q).
  - eapply temporary_writable; eauto.
Qed.
Lemma fit_physical_reserves G m d F nl budget : LayoutOk G -> MemRel G m (dmem d) -> FrameBounds G d F -> TmpFit nl F 0 budget ->
  Reserves (regs d RSP) nl budget d.
Proof.
  intros L M B [Zero|Fit]; [subst budget; intros j J; lia|].
  eapply physical_reserves; [exact L|exact M|exact B|lia].
Qed.
Lemma fit_local_stack G c d F x : LayoutOk G -> FrameBounds G d F -> SlotFit c F -> x<localsCount c ->
  StackAddresses G (localRegion c x d).
Proof.
  intros L B Slots X q; unfold localRegion; destruct (lookupAlloc x (allocation c)) eqn:Alloc; [contradiction|].
  intros [i [I Eq]]; subst q; pose proof (Slots x X Alloc) as XF.
  change (InStack G (Z.to_nat (U (offset (addr d (slot RSP (8*Z.of_nat x))) i)))).
  replace (addr d (slot RSP (8*Z.of_nat x))) with (offset (regs d RSP) (8*x)).
  - rewrite offset_add; rewrite (@frame_offset_coordinate G d F (8*x+i)) by (try assumption; lia).
    apply (@frame_byte_stack G d F); [exact B|lia].
  - unfold addr,slot,offset; cbn [base index displacement]; rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; f_equal; ring.
Qed.
Lemma fit_word_arithmetic G c d F budget : LayoutOk G -> FrameBounds G d F -> LocalsFit c -> TmpFit (localsCount c) F 0 budget ->
  (8*Z.of_nat (localsCount c+budget)<=wordModulus)%Z.
Proof.
  intros L B Local [Zero|Fit]; [subst budget; rewrite Nat.add_0_r; exact Local|].
  eapply physical_frame_fit; [exact L|exact B|lia].
Qed.
Print Assumptions fit_local_stack.
Print Assumptions fit_word_arithmetic.
End AguaLPhysicalFrameFit.
