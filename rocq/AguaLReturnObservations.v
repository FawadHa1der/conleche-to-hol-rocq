(** Source observations after writing a direct-return destination. retSafe
    supplies the exact unread-register fact; byte frames protect all heap,
    table and stack observations used by later return expressions. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64 X64Frames X64RegFrame X64FullFrame AguaL AguaLCompileExpr AguaLExprFacts
  AguaLGenObserve AguaLGenStoreValue AguaLFullObserve AguaLCompileContext AguaLCompileValues AguaLCommandRegisters
  AguaLWordHeapStore AguaLDirectReturnFacts.
Import ListNotations X64 X64Frames X64RegFrame X64FullFrame AguaLCompileExpr AguaLExprFacts
  AguaLGenObserve AguaLGenStoreValue AguaLFullObserve AguaLCompileContext AguaLCompileValues AguaLCommandRegisters
  AguaLWordHeapStore AguaLDirectReturnFacts.
Set Implicit Arguments.
Module AguaLReturnObservations.
Definition returnValueRegs c r := regUnion (oneReg r) (fun q=>In q (pool c)).
Lemma return_value_safe c w l d e r : PoolPre c w l d e (pool c) -> r<>RSP -> r<>R15 ->
  readsReg (allocation c) r e=false -> RegSafe (exprContext c) e (returnValueRegs c r).
Proof. intros P SP Table Read; apply regSafe_union; [apply readsReg_false_safe; assumption|exact (pool_registers P)]. Qed.
Lemma return_value_table c r : r<>R15 -> ~returnValueRegs c r R15.
Proof.
  intros Not [Eq|Pool]; [unfold oneReg in Eq; congruence|].
  destruct (@pool_no_reserved c R15 Pool) as [_ [_ [_ N]]]; apply N; reflexivity.
Qed.
Lemma return_value_stack c r : r<>RSP -> ~returnValueRegs c r RSP.
Proof.
  intros Not [Eq|Pool]; [unfold oneReg in Eq; congruence|].
  destruct (@pool_no_reserved c RSP Pool) as [N _]; apply N; reflexivity.
Qed.
Theorem poolPre_returnFrame c w l d t e r A : PoolPre c w l d e (pool c) ->
  r<>RSP -> r<>R15 -> r<>RSI -> readsReg (allocation c) r e=false -> Safe (exprContext c) w l d e A ->
  FullFrame (returnValueRegs c r) A d t -> PoolPre c w l t e (pool c).
Proof.
  intros P SP Table Tier Read Safe Frame; constructor.
  - exact (AguaLGenStoreValue.pool_distinct P).
  - exact (pool_table P).
  - exact (pool_tier P).
  - eapply facts_fullFrame; [exact Frame|apply return_value_table,Table|
      eapply return_value_safe; [exact P|exact SP|exact Table|exact Read]|exact (pool_source P)|exact Safe].
  - exact (pool_registers P).
  - intros x X; rewrite (full_regs Frame RSI); [apply (pool_cache P),X|].
    intros [Eq|Pool]; [unfold oneReg in Eq; congruence|exact (pool_tier P X Pool)].
  - intros a off Off; rewrite (descriptor_full_frame _ Frame (return_value_table Table)); apply (pool_relative P),Off.
Qed.
Theorem safe_returnFrame c w l d t e r A B : PoolPre c w l d e (pool c) ->
  r<>RSP -> r<>R15 -> readsReg (allocation c) r e=false -> Safe (exprContext c) w l d e B ->
  FullFrame (returnValueRegs c r) A d t -> Safe (exprContext c) w l t e B.
Proof.
  intros P SP Table Read Safe Frame; eapply safe_fullFrame; [exact Frame|apply return_value_table,Table|
    eapply return_value_safe; [exact P|exact SP|exact Table|exact Read]|exact Safe].
Qed.
Print Assumptions poolPre_returnFrame.
End AguaLReturnObservations.
