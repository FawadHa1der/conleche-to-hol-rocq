(** The actual initial MOV/CMP/JB allocation guard. The check is unsigned
    and its fall-through leaves the complete incoming ABI intact. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Hoare X64BranchHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLAbiStorePrefix AguaLAbiGuard
  AguaLAbiCall AguaLAbiDescriptorValues.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Hoare X64BranchHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLGenContract AguaLAbiStorePrefix AguaLAbiGuard
  AguaLAbiCall AguaLAbiDescriptorValues.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLDriverGuard.
Definition driverGuardCode need label := [movRI RAX need]++setupGuard (Reg R9) (RM (Reg RAX)) CB label.
Definition driverGuardState need d := setFlags (setReg d RAX need)
  (subFlags (regs d R9) need (sub (regs d R9) need)).
Theorem driver_guard_branch need label d :
  BranchTriple (driverGuardCode need label) label (Z.ltb (U (regs d R9)) (U need))
    (fun u=>u=d) (fun u=>u=driverGuardState need d).
Proof.
  unfold driverGuardCode; eapply triple_branch_bind; [apply immediate_exact|]; intros u ->.
  apply setup_guard_correct; [reflexivity|reflexivity|apply cmp_unsigned_below].
Qed.
Lemma driver_guard_memory need d : dmem (driverGuardState need d)=dmem d.
Proof. reflexivity. Qed.
Lemma driver_guard_register need d r : r<>RAX -> regs (driverGuardState need d) r=regs d r.
Proof. intro Different; change (putReg (regs d) RAX need r=regs d r); apply putReg_other,Different. Qed.
Theorem driver_guard_call need base size ip pp sp input pins target d :
  AbiCall base size ip pp sp input pins target d ->
  AbiCall base size ip pp sp input pins target (driverGuardState need d).
Proof.
  intro Call; constructor; try (rewrite driver_guard_register by discriminate); try (rewrite driver_guard_memory).
  - destruct (call_registers Call) as [Base Input InputLength Pins PinLength]; constructor;
      rewrite driver_guard_register by discriminate; assumption.
  - exact (call_size Call).
  - exact (call_stack Call).
  - exact (call_input Call).
  - exact (call_pins Call).
  - exact (call_zero Call).
  - exact (call_region_fit Call).
  - exact (call_input_fit Call).
  - exact (call_pin_fit Call).
  - exact (call_input_region Call).
  - exact (call_pin_region Call).
  - exact (call_buffers Call).
  - exact (call_return Call).
  - exact (call_caller Call).
  - exact (call_stack_room Call).
  - exact (call_stack_fit Call).
Qed.
Print Assumptions driver_guard_branch.
Print Assumptions driver_guard_call.
End AguaLDriverGuard.
