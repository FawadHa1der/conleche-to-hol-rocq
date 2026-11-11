(** The real post-call CMP/JNE and marker MOV/CMP/JB branches. Branch
    decisions are derived from fixed-width instruction flags; both taken
    and fall-through paths retain their concrete resulting states. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Hoare X64BranchHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLAbiStorePrefix AguaLAbiGuard.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Hoare X64BranchHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLAbiStorePrefix AguaLAbiGuard.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLDriverBranches.
Definition driverStatusCode label := setupGuard (Reg RDX) (Imm 0) CNE label.
Definition driverStatusState d := setFlags d (subFlags (regs d RDX) (W 0) (sub (regs d RDX) (W 0))).
Definition driverMarkerCode label := [movRI RCX (W halfModulus)]++setupGuard (Reg RAX) (RM (Reg RCX)) CB label.
Definition driverMarkerState d := setFlags (setReg d RCX (W halfModulus))
  (subFlags (regs d RAX) (W halfModulus) (sub (regs d RAX) (W halfModulus))).
Theorem driver_status_branch label d :
  BranchTriple (driverStatusCode label) label (negb (eqb (regs d RDX) (W 0)))
    (fun u=>u=d) (fun u=>u=driverStatusState d).
Proof. apply setup_guard_correct; [reflexivity|reflexivity|apply cmp_not_equal]. Qed.
Lemma driver_half_word : U (W halfModulus)=halfModulus.
Proof. reflexivity. Qed.
Theorem driver_marker_branch label d :
  BranchTriple (driverMarkerCode label) label (Z.ltb (U (regs d RAX)) halfModulus)
    (fun u=>u=d) (fun u=>u=driverMarkerState d).
Proof.
  unfold driverMarkerCode; eapply triple_branch_bind; [apply immediate_exact|]; intros u ->.
  eapply setup_guard_correct; [reflexivity|reflexivity|].
  rewrite cmp_unsigned_below,driver_half_word; reflexivity.
Qed.
Lemma driver_status_memory d : dmem (driverStatusState d)=dmem d.
Proof. reflexivity. Qed.
Lemma driver_status_register d r : regs (driverStatusState d) r=regs d r.
Proof. reflexivity. Qed.
Lemma driver_marker_memory d : dmem (driverMarkerState d)=dmem d.
Proof. reflexivity. Qed.
Lemma driver_marker_register d r : r<>RCX -> regs (driverMarkerState d) r=regs d r.
Proof. intro Different; change (putReg (regs d) RCX (W halfModulus) r=regs d r); apply putReg_other,Different. Qed.
Lemma driver_marker_value d : regs (driverMarkerState d) RCX=W halfModulus.
Proof. reflexivity. Qed.
Print Assumptions driver_status_branch.
Print Assumptions driver_marker_branch.
End AguaLDriverBranches.
