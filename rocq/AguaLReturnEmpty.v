(** Empty Return follows the actual selector: zero the available result
    registers directly for up to six results, otherwise use the proved
    table-capable fallback. Every declared result is explicitly zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame X64FullFrame X64BranchHoare X64JumpHoare
  AguaL AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLResultRegisters AguaLResultsContract AguaLReturnFallback.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame X64FullFrame X64BranchHoare X64JumpHoare
  AguaLCompileContext AguaLCompileValues AguaLCompileStmt AguaLResultRegisters AguaLResultsContract AguaLReturnFallback.
Set Implicit Arguments.
Module AguaLReturnEmpty.
Lemma return_empty_factor c path : compileS c path (AguaL.Return [])=
  (if (resultCount c<=?maxRes)%nat then zeroRes 0 (resultCount c) else returnStackValues c [])++[Instruction (Jump (returnLabel c))].
Proof. cbn [compileS]; unfold retDirect,retOk,returnStackValues; cbn [compileArgs]; destruct (resultCount c<=?maxRes)%nat; reflexivity. Qed.
Theorem compile_return_empty c w l d path budget : ReturnPre c w l d [] budget ->
  BranchTriple (compileS c path (AguaL.Return [])) (returnLabel c) true (fun t=>t=d) (fun t=>ReturnResult c d [] [] t).
Proof.
  intro P; rewrite return_empty_factor; destruct (resultCount c<=?maxRes)%nat eqn:Small.
  - apply Nat.leb_le in Small; eapply triple_branch; [|apply jump_branch].
    eapply triple_weaken; [intros t Eq; exact Eq| |apply zeroRes_correct; cbn; exact Small].
    intros t [F Values]; constructor.
    + apply full_from_register; eapply rf_weaken; [|exact F].
      intros r [j [J Eq]]; right; right; right; exists j; repeat split; try lia; exact Eq.
    + intros j J; unfold ResultAt; rewrite (proj2 (Nat.ltb_lt j maxRes) ltac:(lia)).
      change (regs t (resReg j)=nth j [] (W 0)); rewrite nth_overflow by (cbn; lia); apply Values; lia.
  - eapply triple_branch; [eapply returnStackValues_correct; [reflexivity|exact P]|apply jump_branch].
Qed.
Print Assumptions compile_return_empty.
End AguaLReturnEmpty.
