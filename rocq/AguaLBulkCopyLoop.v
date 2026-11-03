(** Full finite termination/refinement of the actual nonempty copy loop.
    The recursive memory specification is interpreted by every executed
    load/store/branch; the proof does not replace the loop by a primitive. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare
  AguaLCompilerLeaf AguaLCompilerRead AguaLBulkCopyStep AguaLBulkCopyBranch AguaLBulkCopyMemory AguaLBulkCopyInvariant.
Import ListNotations X64Words X64 X64Parse X64Layout X64Hoare X64BranchHoare AguaLCompilerLeaf AguaLCompilerRead
  AguaLBulkCopyStep AguaLBulkCopyBranch AguaLBulkCopyMemory AguaLBulkCopyInvariant.
Set Implicit Arguments.
Module AguaLBulkCopyLoop.
Lemma copy_head_address p (h:Host p) k kind delta begin endAddr :
  Segment p k (copyLoop kind delta begin endAddr) -> labels (hostExecutable h) begin=addrOf h k.
Proof.
  intro C; unfold copyLoop in C; cbn [app] in C.
  rewrite (segment_label h C),(@labelSizeZero p h k begin (segment_head C)); reflexivity.
Qed.
Lemma copy_zero_memory kind delta m source destination final : CopyMemory kind delta 0 m source destination final -> final=m.
Proof. intro H; inversion H; reflexivity. Qed.
Theorem copyLoop_nonempty n : forall kind delta begin endAddr d endValue final,
  CopyMemory kind delta (Datatypes.S n) (dmem d) (regs d RCX) (regs d RDX) final ->
  CopyLoopPre delta (Datatypes.S n) d endAddr endValue ->
  Triple (copyLoop kind (Z.of_nat delta) begin endAddr) (fun t=>t=d)
    (fun t=>CopyLoopResult delta (Datatypes.S n) d final t).
Proof.
  induction n as [|n IH]; intros kind delta begin endAddr d endValue final Memory P;
    inversion Memory as [|nn mm source destination v result Read Owned Tail]; subst.
  - assert (Once: BranchTriple (copyLoop kind (Z.of_nat delta) begin endAddr) begin false
      (fun t=>t=d) (fun t=>CopyStepResult (Z.of_nat delta) d v t)).
    { pose proof (@copyLoop_iteration kind (Z.of_nat delta) begin endAddr d v endValue
        ltac:(rewrite slot_zero; exact Read) ltac:(rewrite slot_zero; exact Owned) (cl_free P)
        (@copy_head_separate delta 0 d endAddr endValue P) (cl_saved P)) as Run.
      rewrite (copy_branch_count P) in Run; exact Run. }
    pose proof (@copy_zero_memory kind delta _ _ _ _ Tail) as Final; subst final.
    eapply triple_weaken; [intros t E; exact E| |exact Once].
    intros t Step; apply copy_single_result; exact Step.
  - assert (Once: BranchTriple (copyLoop kind (Z.of_nat delta) begin endAddr) begin true
      (fun t=>t=d) (fun t=>CopyStepResult (Z.of_nat delta) d v t)).
    { pose proof (@copyLoop_iteration kind (Z.of_nat delta) begin endAddr d v endValue
        ltac:(rewrite slot_zero; exact Read) ltac:(rewrite slot_zero; exact Owned) (cl_free P)
        (@copy_head_separate delta (Datatypes.S n) d endAddr endValue P) (cl_saved P)) as Run.
      rewrite (copy_branch_count P) in Run; exact Run. }
    intros p h k current K Code Same Next; subst current.
    eapply Once; [exact Code|reflexivity|]. intros mid Step.
    rewrite (@copy_head_address p h k kind (Z.of_nat delta) begin endAddr Code).
    eapply (IH kind delta begin endAddr mid endValue final).
    + eapply copy_memory_tail; [exact Step|exact Tail].
    + eapply copy_tail_pre; [exact P|exact Step].
    + exact Code.
    + reflexivity.
    + intros t Rest; apply Next; eapply copy_result_iteration; [exact Step|exact Rest].
Qed.
Theorem copyLoop_positive kind delta n begin endAddr d endValue final : (0<n)%nat ->
  CopyMemory kind delta n (dmem d) (regs d RCX) (regs d RDX) final -> CopyLoopPre delta n d endAddr endValue ->
  Triple (copyLoop kind (Z.of_nat delta) begin endAddr) (fun t=>t=d) (fun t=>CopyLoopResult delta n d final t).
Proof. intros Positive; destruct n; [lia|apply copyLoop_nonempty]. Qed.
Print Assumptions copyLoop_nonempty.
End AguaLBulkCopyLoop.
