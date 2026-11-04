(** Actual status writes and jumps at trampoline exits. These preserve all
    saved-memory contents and the RBP pointer used by the common epilogue. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64BranchHoare X64JumpHoare
  AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLTrampolineSetup AguaLGenContract AguaLStatementContract AguaLCompilerOutcome.
Import ListNotations X64Words X64 X64Parse X64Hoare X64BranchHoare X64JumpHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLTrampolineSetup AguaLGenContract AguaLStatementContract AguaLCompilerOutcome.
Open Scope string_scope.
Set Implicit Arguments.
Module AguaLTrampolineStatus.
Definition statusJump n := [movRI RDX (W n);Instruction (Jump "ca_finish")].
Definition abortStatus := [movRR RAX RBX;movRI RDX (W 2)].
Definition abortState d := setReg (setReg d RAX (regs d RBX)) RDX (W 2).
Lemma move_immediate_exact d r v : Triple [movRI r v] (fun u=>u=d) (fun u=>u=setReg d r v).
Proof.
  eapply triple_weaken; [|intros u E; exact E|apply triple_movRI]. intros u ->; rewrite word_signed_roundtrip; reflexivity.
Qed.
Theorem status_jump_correct n d : BranchTriple (statusJump n) "ca_finish" true (fun u=>u=d) (fun u=>u=setReg d RDX (W n)).
Proof.
  change (BranchTriple ([movRI RDX (W n)]++[Instruction (Jump "ca_finish")]) "ca_finish" true
    (fun u=>u=d) (fun u=>u=setReg d RDX (W n))).
  eapply triple_branch; [apply move_immediate_exact|apply jump_branch].
Qed.
Theorem abort_status_correct d : Triple abortStatus (fun u=>u=d) (fun u=>u=abortState d).
Proof.
  change (Triple ([movRR RAX RBX]++[movRI RDX (W 2)]) (fun u=>u=d) (fun u=>u=abortState d)).
  eapply triple_bind; [apply move_reg_exact|]. intros u ->; apply move_immediate_exact.
Qed.
Lemma exhausted_outcome G r d : ProgramOutcome G r (setReg d RDX (W 1)).
Proof. left; reflexivity. Qed.
Lemma aborted_outcome G d value : regs d RBX=value -> OutcomeRel G (AguaL.Error (AguaL.Aborted value)) (abortState d).
Proof. intro Value; split; [reflexivity|exact Value]. Qed.
Lemma plain_error_outcome G d e : PlainError e -> OutcomeRel G (AguaL.Error e) (abortState (setReg d RBX (W 0))).
Proof.
  intros [Fuel Code]; destruct e; [contradiction| | |]; split; try reflexivity; symmetry; exact Code.
Qed.
Lemma status_success G vs m d : ProgramResults G vs d -> AguaLPhysicalMemory.AguaLPhysicalMemory.MemRel G m (dmem d) ->
  OutcomeRel G (AguaL.Ok (vs,m)) (setReg d RDX (W 0)).
Proof.
  intros [Size Values] Memory; split; [reflexivity|split; [split; [exact Size|]|exact Memory]].
  intros i I; specialize (Values i I); unfold ProgramResultAt in *; destruct (i<?AguaLCompileContext.AguaLCompileContext.maxRes)%nat; [|exact Values].
  destruct i as [|[|[|[|[|i]]]]]; exact Values.
Qed.
Print Assumptions status_jump_correct.
Print Assumptions abort_status_correct.
End AguaLTrampolineStatus.
