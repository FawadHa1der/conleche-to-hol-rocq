(** Finite remaining-count invariant for the concrete bulk loop. The saved
    end pointer, address bounds, and store separation are preserved by one
    complete machine iteration. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame
  AguaLCompilerLeaf AguaLHeapView AguaLGenObserve AguaLBulkCopyStep AguaLBulkCopyBranch AguaLBulkCopyMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames X64FullFrame AguaLCompilerLeaf AguaLHeapView AguaLGenObserve
  AguaLBulkCopyStep AguaLBulkCopyBranch AguaLBulkCopyMemory.
Set Implicit Arguments.
Module AguaLBulkCopyInvariant.
Record CopyLoopPre delta n d endAddr endValue : Prop := {
  cl_positive : (0<delta)%nat;
  cl_fit : (U (regs d RCX)+Z.of_nat (delta*n)<wordModulus)%Z;
  cl_end : endValue=offset (regs d RCX) (delta*n);
  cl_free : AddressFree copyStepRegs endAddr;
  cl_saved : load 8 (dmem d) (addr d endAddr)=Some (U endValue);
  cl_separate : forall j,(j<n)%nat -> wordSafe (region (offset (regs d RDX) (8*j)) 8) (addr d endAddr)
}.
Lemma copy_head_separate delta n d endAddr endValue : CopyLoopPre delta (Datatypes.S n) d endAddr endValue ->
  wordSafe (region (addr d (slot RDX 0)) 8) (addr d endAddr).
Proof. intro P; pose proof (cl_separate P (j:=0%nat) ltac:(lia)) as S; cbn [Nat.mul] in S; rewrite offset_zero in S; rewrite slot_zero; exact S. Qed.
Lemma copy_head_unsigned delta n d endAddr endValue : CopyLoopPre delta (Datatypes.S n) d endAddr endValue ->
  U (offset (regs d RCX) delta)=(U (regs d RCX)+Z.of_nat delta)%Z.
Proof. intro P; apply offset_unsigned; pose proof (cl_fit P); rewrite Nat2Z.inj_mul,Nat2Z.inj_succ in H; nia. Qed.
Lemma copy_branch_count delta n d endAddr endValue : CopyLoopPre delta (Datatypes.S n) d endAddr endValue ->
  Z.ltb (U (add (regs d RCX) (W (Z.of_nat delta)))) (U endValue)=Nat.ltb 0 n.
Proof.
  intro P; rewrite add_offset,(copy_head_unsigned P),(cl_end P),offset_unsigned by exact (cl_fit P).
  destruct n as [|n]; cbn [Nat.ltb].
  - apply Z.ltb_ge; rewrite Nat.mul_1_r; lia.
  - apply Z.ltb_lt; pose proof (cl_positive P); rewrite Nat2Z.inj_mul,!Nat2Z.inj_succ; nia.
Qed.
Theorem copy_tail_pre delta n d t v endAddr endValue : CopyLoopPre delta (Datatypes.S n) d endAddr endValue ->
  CopyStepResult (Z.of_nat delta) d v t -> CopyLoopPre delta n t endAddr endValue.
Proof.
  intros P Step; constructor.
  - exact (cl_positive P).
  - rewrite (copy_step_source Step),add_offset,(copy_head_unsigned P).
    pose proof (cl_fit P); rewrite !Nat2Z.inj_mul,Nat2Z.inj_succ in *; nia.
  - rewrite (copy_step_source Step),add_offset,offset_add,(cl_end P); f_equal; lia.
  - exact (cl_free P).
  - eapply copy_end_preserved; [exact Step|exact (cl_free P)|exact (@copy_head_separate delta n d endAddr endValue P)|exact (cl_saved P)].
  - intros j J; rewrite (@addr_fullFrame copyStepRegs _ d t endAddr (copy_step_frame Step) (cl_free P)),
      (copy_step_destination Step); change (W 8) with (W (Z.of_nat 8)).
    rewrite add_offset,offset_add; replace (8+8*j)%nat with (8*Datatypes.S j)%nat by lia.
    apply (cl_separate P); lia.
Qed.
Lemma copy_memory_tail kind delta n d t v final : CopyStepResult (Z.of_nat delta) d v t ->
  CopyMemory kind delta n (store 8 (dmem d) (regs d RDX) (U v)) (offset (regs d RCX) delta) (offset (regs d RDX) 8) final ->
  CopyMemory kind delta n (dmem t) (regs t RCX) (regs t RDX) final.
Proof.
  intros Step Memory; rewrite (copy_step_memory Step),slot_zero,(copy_step_source Step),(copy_step_destination Step).
  change (W 8) with (W (Z.of_nat 8)); rewrite !add_offset; exact Memory.
Qed.
Lemma copy_single_result delta d t v : CopyStepResult (Z.of_nat delta) d v t ->
  CopyLoopResult delta 1 d (store 8 (dmem d) (regs d RDX) (U v)) t.
Proof.
  intro Step; constructor.
  - change (FullFrame copyStepRegs (region (regs d RDX) 8) d t).
    pose proof (copy_step_frame Step) as F; rewrite slot_zero in F; exact F.
  - rewrite (copy_step_memory Step),slot_zero; reflexivity.
  - rewrite (copy_step_source Step),add_offset,Nat.mul_1_r; reflexivity.
  - rewrite (copy_step_destination Step); change (W 8) with (W (Z.of_nat 8)); rewrite add_offset; reflexivity.
Qed.
Print Assumptions copy_tail_pre.
End AguaLBulkCopyInvariant.
