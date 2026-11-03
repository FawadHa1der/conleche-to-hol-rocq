(** Finite sequential memory-copy specification. Each next read observes
    memory after the preceding store. This models overlapping L.copy64;
    separated byte-source storage is proved to retain L.copy8w's fixed
    source bytes. This is a data specification, not
    an assumed machine execution/refinement certificate. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64RegFrame X64FullFrame
  AguaLCompilerLeaf AguaLCompilerRead AguaLBulkCopyStep.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames X64RegFrame X64FullFrame
  AguaLCompilerLeaf AguaLCompilerRead AguaLBulkCopyStep.
Set Implicit Arguments.
Module AguaLBulkCopyMemory.
Inductive CopyMemory kind delta : nat->memory->word->word->memory->Prop :=
| CopyMemoryZero : forall m source destination,CopyMemory kind delta 0 m source destination m
| CopyMemoryStep : forall n m source destination v final,
    load (readWidth kind) m source=Some (U v) ->
    (exists old,load 8 m destination=Some old) ->
    CopyMemory kind delta n (store 8 m destination (U v)) (offset source delta) (offset destination 8) final ->
    CopyMemory kind delta (Datatypes.S n) m source destination final.
Lemma slot_zero d r : addr d (slot r 0)=regs d r.
Proof. unfold slot,addr; cbn [base index displacement]; rewrite !Z.add_0_r; apply W_U. Qed.
Lemma add_offset a n : add a (W (Z.of_nat n))=offset a n.
Proof. unfold add,offset; rewrite U_W,Z.add_comm,W_add_mod; f_equal; ring. Qed.
Lemma offset_unsigned a n : (U a+Z.of_nat n<wordModulus)%Z -> U (offset a n)=(U a+Z.of_nat n)%Z.
Proof. intro Fit; unfold offset; rewrite U_W; apply Z.mod_small; pose proof (U_range a); lia. Qed.
Record CopyLoopResult delta n d final t : Prop := {
  copy_loop_frame : FullFrame copyStepRegs (region (regs d RDX) (8*n)) d t;
  copy_loop_memory : dmem t=final;
  copy_loop_source : regs t RCX=offset (regs d RCX) (delta*n);
  copy_loop_destination : regs t RDX=offset (regs d RDX) (8*n)
}.
Lemma copy_frames_iteration d mid t delta n v : CopyStepResult (Z.of_nat delta) d v mid ->
  FullFrame copyStepRegs (region (regs mid RDX) (8*n)) mid t ->
  FullFrame copyStepRegs (region (regs d RDX) (8*Datatypes.S n)) d t.
Proof.
  intros Step Tail; eapply full_weaken with (A:=regUnion copyStepRegs copyStepRegs)
    (B:=union (region (addr d (slot RDX 0)) 8) (region (regs mid RDX) (8*n))); [intros r [R|R]; exact R| |eapply full_trans; [exact (copy_step_frame Step)|exact Tail]].
  intros q [[i [I Eq]]|[i [I Eq]]].
  - exists i; split; [lia|rewrite slot_zero in Eq; exact Eq].
  - rewrite (copy_step_destination Step) in Eq; change (W 8) with (W (Z.of_nat 8)) in Eq.
    rewrite add_offset,offset_add in Eq; exists (8+i)%nat; split; [lia|exact Eq].
Qed.
Lemma copy_result_iteration d mid t delta n v final : CopyStepResult (Z.of_nat delta) d v mid ->
  CopyLoopResult delta n mid final t -> CopyLoopResult delta (Datatypes.S n) d final t.
Proof.
  intros Step Tail; constructor.
  - eapply copy_frames_iteration; [exact Step|exact (copy_loop_frame Tail)].
  - exact (copy_loop_memory Tail).
  - rewrite (copy_loop_source Tail),(copy_step_source Step),add_offset,offset_add.
    f_equal; lia.
  - rewrite (copy_loop_destination Tail),(copy_step_destination Step); change (W 8) with (W (Z.of_nat 8)).
    rewrite add_offset,offset_add; f_equal; lia.
Qed.
Print Assumptions copy_result_iteration.
End AguaLBulkCopyMemory.
