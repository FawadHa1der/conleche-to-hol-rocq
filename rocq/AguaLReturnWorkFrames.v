(** Temporary-only error frames for return evaluation. The register set
    contains all actual result registers and scratch/pool registers, but
    never RSP/RBP/R14/R15. No result cells are written before evaluation
    succeeds. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame X64FullFrame AguaL AguaLTemps AguaLCompileExpr AguaLCompileContext
  AguaLCommandRegisters AguaLGenObserve AguaLValueRefinement AguaLResultRegisters AguaLDirectReturnContract AguaLPhysicalReturnPost.
Import ListNotations X64Words X64 X64Frames X64RegFrame X64FullFrame AguaLTemps AguaLCompileExpr AguaLCompileContext
  AguaLCommandRegisters AguaLGenObserve AguaLValueRefinement AguaLResultRegisters AguaLDirectReturnContract AguaLPhysicalReturnPost.
Set Implicit Arguments.
Module AguaLReturnWorkFrames.
Definition returnWork c r := In r (pool c) \/ scratch r \/ exists j,r=resReg j.
Lemma work_control_free c r : In r [RSP;RBP;R14;R15] -> ~returnWork c r.
Proof.
  intros Reserved [Pool|[Scratch|[j Eq]]].
  - pose proof (@pool_no_reserved c r Pool) as [SP [BP [Fuel Table]]]; cbn [In] in Reserved; intuition congruence.
  - cbn [In] in Reserved; unfold scratch in Scratch; intuition congruence.
  - exact (@result_not_control j r Reserved Eq).
Qed.
Lemma value_regs_work c r fr : (exists j,r=resReg j) -> (forall q,In q fr -> In q (pool c)) ->
  forall q,valueRegs r fr q -> returnWork c q.
Proof.
  intros Result Pool q [[Eq|In]|Scratch]; [subst q; right; right; exact Result|left; apply Pool,In|right; left; exact Scratch].
Qed.
Lemma value_memory_work c d e budget : (tempsE e<=budget)%nat -> forall q,valueMem c d e q -> directMemory c d budget q.
Proof. intro Bound; unfold valueMem,AguaLExprContract.AguaLExprContract.footprint,directMemory; cbn [localCount exprContext]; apply temp_mono; lia. Qed.
Lemma direct_regs_work c i es fr : (forall q,In q fr -> In q (pool c)) -> forall q,directRegisters i es fr q -> returnWork c q.
Proof. intros Pool q [[j [_ Eq]]|[In|Scratch]]; [right; right; exists j; exact Eq|left; apply Pool,In|right; left; exact Scratch]. Qed.
Lemma work_stack c A d u : FullFrame (returnWork c) A d u -> regs u RSP=regs d RSP.
Proof. intro Fm; apply (full_regs Fm),work_control_free; cbn [In]; auto. Qed.
Print Assumptions work_control_free.
End AguaLReturnWorkFrames.
