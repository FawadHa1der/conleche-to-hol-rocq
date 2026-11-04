(** The upstream Inv frame inequalities imply ownership and physical-stack
    containment of every local/temporary byte used by the actual compiler. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64MemoryOwnership
  AguaLCompilerLeaf AguaLTemps AguaLArithmetic AguaLCompileContext AguaLLocalTarget AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalRegions AguaLPhysicalSeparation AguaLProtectedMemory AguaLStatementPost.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64MemoryOwnership
  AguaLCompilerLeaf AguaLTemps AguaLArithmetic AguaLCompileContext AguaLLocalTarget AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalRegions AguaLPhysicalSeparation AguaLProtectedMemory AguaLStatementPost.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLPhysicalFrame.
Definition FrameBounds G d F := stackLow G<=Z.to_nat (U (regs d RSP)) /\ frameTop d F+8<=stackHigh G.
Lemma frame_byte_stack G d F i : FrameBounds G d F -> i<8*F -> InStack G (Z.to_nat (U (regs d RSP))+i).
Proof. unfold FrameBounds,frameTop,InStack; lia. Qed.
Lemma frame_byte_bound G d F i : LayoutOk G -> FrameBounds G d F -> i<8*F ->
  (Z.of_nat (Z.to_nat (U (regs d RSP))+i)<wordModulus)%Z.
Proof. intros L B I; pose proof (@frame_byte_stack G d F i B I) as [_ Hi]; pose proof (layout_stack_end L); lia. Qed.
Lemma frame_offset_coordinate G d F i : LayoutOk G -> FrameBounds G d F -> i<8*F ->
  Z.to_nat (U (offset (regs d RSP) i))=Z.to_nat (U (regs d RSP))+i.
Proof.
  intros L B I; rewrite <-(address_coordinate (regs d RSP)) at 1; apply coordinate_offset; eapply frame_byte_bound; eauto.
Qed.
Theorem temporary_stack_addresses G d F nl first count : LayoutOk G -> FrameBounds G d F -> nl+first+count<=F ->
  StackAddresses G (tempRegion (regs d RSP) nl first count).
Proof.
  intros L B Fit q [j [[Lo Hi] [i [I Eq]]]]; subst q; unfold tmpAddr; rewrite offset_add.
  rewrite (@frame_offset_coordinate G d F (8*(nl+j)+i)) by (try assumption; lia).
  apply (@frame_byte_stack G d F); [exact B|lia].
Qed.
Theorem temporary_writable G d F nl first count : LayoutOk G -> FrameBounds G d F -> nl+first+count<=F ->
  forall q,tempRegion (regs d RSP) nl first count q -> WritableAddress G (frameTop d F) q.
Proof.
  intros L B Fit q [j [[Lo Hi] [i [I Eq]]]]; subst q; unfold WritableAddress,tmpAddr; rewrite offset_add.
  rewrite (@frame_offset_coordinate G d F (8*(nl+j)+i)) by (try assumption; lia).
  unfold Writable; left; unfold FrameBounds,frameTop in *; lia.
Qed.
Theorem local_stack_addresses G c d F x : LayoutOk G -> FrameBounds G d F -> localsCount c<=F -> x<localsCount c ->
  StackAddresses G (localRegion c x d).
Proof.
  intros L B Fit X q; unfold localRegion; destruct (lookupAlloc x (allocation c)); [contradiction|].
  intros [i [I Eq]]; subst q; change (InStack G (Z.to_nat (U (offset (addr d (slot RSP (8*Z.of_nat x))) i)))).
  replace (addr d (slot RSP (8*Z.of_nat x))) with (offset (regs d RSP) (8*x)).
  - rewrite offset_add; rewrite (@frame_offset_coordinate G d F (8*x+i)) by (try assumption; lia).
    apply (@frame_byte_stack G d F); [exact B|lia].
  - unfold addr,slot,offset; cbn [base index displacement]; rewrite Nat2Z.inj_mul; cbn [Z.of_nat]; f_equal; ring.
Qed.
Theorem physical_reserves G m d F nl budget : LayoutOk G -> MemRel G m (dmem d) -> FrameBounds G d F -> nl+budget<=F ->
  Reserves (regs d RSP) nl budget d.
Proof.
  intros L M B Fit j J; apply load_owned; intros i I; unfold tmpAddr; rewrite offset_add.
  rewrite <-(address_coordinate (regs d RSP)),address_offset.
  apply (mem_stack M); apply (@frame_byte_stack G d F); [exact B|lia].
Qed.
Lemma physical_frame_fit G d F nl budget : LayoutOk G -> FrameBounds G d F -> nl+budget<=F ->
  (8*Z.of_nat (nl+budget)<=wordModulus)%Z.
Proof. intros L B Fit; pose proof (layout_stack_end L); unfold FrameBounds,frameTop in B; lia. Qed.
Print Assumptions physical_reserves.
Print Assumptions temporary_writable.
End AguaLPhysicalFrame.
