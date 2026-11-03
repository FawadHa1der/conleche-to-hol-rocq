(** Exact frame composition from the direct-return helpers to ReturnResult.
    Register and stack effects are obtained from proved helper contracts. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64FullFrame AguaL AguaLTemps AguaLCompileExpr AguaLExprContract
  AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLCommandRegisters AguaLValueRefinement AguaLArgsContract
  AguaLResultRegisters AguaLResultsContract AguaLReturnFallback AguaLDirectReturnFacts AguaLDirectReturnContract.
Import ListNotations X64Words X64 X64Frames X64RegFrame X64FullFrame AguaLTemps AguaLCompileExpr
  AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLCommandRegisters AguaLValueRefinement AguaLArgsContract
  AguaLResultRegisters AguaLResultsContract AguaLReturnFallback AguaLDirectReturnFacts AguaLDirectReturnContract.
Set Implicit Arguments.
Module AguaLReturnFrames.
Lemma return_stack_free c : ~returnRegs c RSP.
Proof.
  intros [Pool|[S|[CX|[j [_ [_ Eq]]]]]].
  - destruct (@pool_no_reserved c RSP Pool) as [Not _]; apply Not; reflexivity.
  - unfold scratch in S; intuition discriminate.
  - unfold oneReg in CX; discriminate.
  - destruct (resReg_reserved j) as [SP _]; congruence.
Qed.
Lemma direct_return_frame c w l d t first es vs : (1+List.length es<=resultCount c<=maxRes)%nat ->
  DirectResult c w l d first es (pool c) 1 (tempsArgs 0 (first::es)) vs t ->
  FullFrame (returnRegs c) (returnMem c d (first::es)) d t.
Proof.
  intros Bounds R; eapply full_weaken; [| |exact (direct_frame R)].
  - intros r [[j [J Eq]]|[Pool|S]].
    + right; right; right; exists j; repeat split; try lia; exact Eq.
    + left; exact Pool.
    + right; left; exact S.
  - intros q Q; left; unfold argsRegion; rewrite Nat.sub_0_r; exact Q.
Qed.
Lemma rax_return_frame c d ds t first es v : FullFrame (returnRegs c) (returnMem c d (first::es)) d ds ->
  ValueResult c ds first RAX (without RAX (retFree (pool c) 1 es)) t v ->
  FullFrame (returnRegs c) (returnMem c d (first::es)) ds t.
Proof.
  intros Before V; eapply full_weaken; [| |exact (result_frame V)].
  - intros r [[Eq|Pool]|S].
    + right; left; unfold scratch; left; symmetry; exact Eq.
    + left; eapply retFree_subset; eapply without_member,Pool.
    + right; left; exact S.
  - intros q Q; left; unfold valueMem,AguaLExprContract.footprint in Q; rewrite (full_regs Before RSP (@return_stack_free c)) in Q.
    apply args_region_head,Q.
Qed.
Lemma zero_return_frame c d t (first : AguaL.expr) es : (1+List.length es<=resultCount c<=maxRes)%nat ->
  RegFrame (resultRegs (List.length (first::es)) (resultCount c-List.length (first::es))) d t ->
  forall A,FullFrame (returnRegs c) A d t.
Proof.
  intros Bounds F A; apply full_from_register; eapply rf_weaken; [|exact F].
  intros r [j [J Eq]]; right; right; right; exists j; cbn [List.length] in J; repeat split; try lia; exact Eq.
Qed.
Print Assumptions direct_return_frame.
End AguaLReturnFrames.
