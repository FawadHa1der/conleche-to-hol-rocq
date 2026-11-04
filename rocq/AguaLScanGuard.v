(** Empty-range guard and complete finite scan body. The zero case skips
    all byte reads; positive ranges use the proved concrete scan loop. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64RegFrame X64BranchHoare
  AguaL AguaLOperands AguaLCompileExpr AguaLHeapView AguaLGenObserve AguaLGenContract AguaLGenReadPrimitive AguaLGenCompare
  AguaLCompileBlocks AguaLBulkLength AguaLScanSource AguaLScanAdvance AguaLScanIteration AguaLScanInvariant AguaLScanLoop.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64RegFrame X64BranchHoare
  AguaLOperands AguaLCompileExpr AguaLHeapView AguaLGenObserve AguaLGenContract AguaLGenReadPrimitive AguaLGenCompare
  AguaLCompileBlocks AguaLScanSource AguaLScanAdvance AguaLScanIteration AguaLScanInvariant AguaLScanLoop.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScanGuard.
Definition scanGuard endOp finish := [Instruction (Cmp (Reg RAX) endOp);jcc CAE finish].
Definition guardedScan begin finish off endOp := scanGuard endOp finish++scanIteration begin finish off endOp.
Lemma scan_guard_take bs classes off endOp d endValue n : ScanLoopPre bs classes off endOp d endValue n ->
  negb (Z.ltb (U (regs d RAX)) (U endValue))=Nat.eqb n 0.
Proof.
  intro P; rewrite (sl_distance P); destruct n as [|n]; cbn [Nat.eqb].
  - rewrite Z.add_0_r,Z.ltb_irrefl; reflexivity.
  - apply negb_false_iff,Z.ltb_lt; lia.
Qed.
Theorem scanGuard_correct bs classes off endOp d endValue n finish : ScanLoopPre bs classes off endOp d endValue n ->
  BranchTriple (scanGuard endOp finish) finish (Nat.eqb n 0) (fun t=>t=d) (fun t=>RegFrame noRegs d t).
Proof.
  intro P; unfold scanGuard; apply (@prefix_flags_branch [Instruction (Cmp (Reg RAX) endOp)] CAE finish _ _ _).
  eapply cmp_flags_correct with (A:=noRegs) (va:=regs d RAX) (vb:=endValue); [reflexivity|exact (sl_end P)|].
  rewrite cmp_unsigned_above_equal; exact (@scan_guard_take bs classes off endOp d endValue n P).
Qed.
Lemma scan_pre_noRegs bs classes off endOp d t endValue n : ScanLoopPre bs classes off endOp d endValue n ->
  RegFrame noRegs d t -> ScanLoopPre bs classes off endOp t endValue n.
Proof.
  intros P Frame; constructor.
  - rewrite (rf_memory Frame),(rf_regs Frame RCX ltac:(unfold noRegs; tauto)); exact (sl_bytes P).
  - rewrite (rf_memory Frame),(@descriptor_regFrame noRegs d t off Frame ltac:(unfold noRegs; tauto)); exact (sl_classes P).
  - exact (sl_table_size P).
  - rewrite (operand_regFrame endOp Frame); [exact (sl_end P)|apply AguaLBulkLength.AguaLBulkLength.operand_free_none].
  - exact (sl_free P).
  - rewrite (rf_regs Frame RAX ltac:(unfold noRegs; tauto)); exact (sl_distance P).
  - exact (sl_limit P).
Qed.
Lemma scan_result_noRegs bs classes d mid t endValue : RegFrame noRegs d mid ->
  RegValue scanRegs mid t RAX (W (AguaL.scanN bs classes (U (regs mid RAX)) (U endValue))) ->
  RegValue scanRegs d t RAX (W (AguaL.scanN bs classes (U (regs d RAX)) (U endValue))).
Proof.
  intros Guard Loop; constructor.
  - eapply frame_continue; [eapply rf_weaken with (A:=noRegs); [unfold noRegs; contradiction|exact Guard]|exact (rv_frame Loop)|auto].
  - rewrite (rv_value Loop),(rf_regs Guard RAX ltac:(unfold noRegs; tauto)); reflexivity.
Qed.
Theorem guardedScan_correct bs classes off endOp d endValue n begin finish : ScanLoopPre bs classes off endOp d endValue n ->
  Triple (guardedScan begin finish off endOp) (fun t=>t=d)
    (fun t=>RegValue scanRegs d t RAX (W (AguaL.scanN bs classes (U (regs d RAX)) (U endValue)))).
Proof.
  intros P p h k current K Code Same Next; subst current; unfold guardedScan in Code.
  eapply (@scanGuard_correct bs classes off endOp d endValue n finish P);
    [eapply segment_app_left; exact Code|reflexivity|].
  intros mid Guard; destruct n as [|n].
  - change (Eventually (hostExecutable h) K (State mid (labels (hostExecutable h) finish))).
    rewrite (@end_label_address p h k (scanGuard endOp finish++scanLoop begin finish off endOp) finish).
    + rewrite <-app_assoc; apply Next; constructor.
      * eapply rf_weaken with (A:=noRegs); [unfold noRegs; contradiction|exact Guard].
      * rewrite (rf_regs Guard RAX ltac:(unfold noRegs; tauto)); pose proof (sl_distance P) as Distance.
        rewrite Z.add_0_r in Distance; rewrite Distance,scanN_done,W_U; reflexivity.
    + rewrite <-app_assoc; exact Code.
  - change (Eventually (hostExecutable h) K (State mid (addrOf h (k+List.length (scanGuard endOp finish))))).
    eapply (@scanLoop_nonempty n bs classes off endOp mid endValue begin finish).
    + eapply scan_pre_noRegs; [exact P|exact Guard].
    + eapply segment_app_right; exact Code.
    + reflexivity.
    + intros t Loop; specialize (Next t (@scan_result_noRegs bs classes d mid t endValue Guard Loop)).
      unfold guardedScan in Next; rewrite List.length_app in Next.
      replace (k+List.length (scanGuard endOp finish)+List.length (scanIteration begin finish off endOp))%nat with
        (k+(List.length (scanGuard endOp finish)+List.length (scanIteration begin finish off endOp)))%nat by lia; exact Next.
Qed.
Print Assumptions guardedScan_correct.
End AguaLScanGuard.
