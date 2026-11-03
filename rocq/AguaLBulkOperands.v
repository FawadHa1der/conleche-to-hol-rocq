(** Exact block-operand restriction and its concrete value/register safety
    consequences. Arbitrary expressions are not silently accepted as bulk
    operands: isBlockOperand matches the upstream Compiler/WF gate. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64 X64Frames X64RegFrame AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr
  AguaLGenObserve AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks.
Import ListNotations X64 X64Frames X64RegFrame AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr
  AguaLGenObserve AguaLCompileContext AguaLAllocationFacts AguaLCompileBlocks.
Set Implicit Arguments.
Module AguaLBulkOperands.
Definition isBlockOperand e := match e with
  | AguaL.Const w=>fitsImm32 w|AguaL.Var _|AguaL.Glob _|AguaL.Len8 _|AguaL.Len64 _=>true|_=>false end.
Lemma block_operand_exists c e : isBlockOperand e=true -> exists o,simpleOp (leafContext (exprContext c)) e=Some o.
Proof.
  destruct e; cbn [isBlockOperand simpleOp]; try discriminate; try (intros; eexists; reflexivity).
  intro Fit; rewrite Fit; eexists; reflexivity.
Qed.
Theorem block_operand_value c e d v : isBlockOperand e=true -> Ready (leafContext (exprContext c)) e d v ->
  operandValue d (opnd c e)=Some v.
Proof. intros WF Value; destruct (@block_operand_exists c e WF) as [o O]; unfold opnd; rewrite O; eapply simpleOp_ready; eauto. Qed.
Lemma block_operand_scratch_free c e : AllocationGood c -> OperandFree scratch (opnd c e).
Proof.
  intro Good; unfold opnd; destruct e; cbn [simpleOp OperandFree]; try exact I;
    try (cbn [AddressFree slot base index]; unfold scratch; intuition discriminate).
  - destruct (fitsImm32 w); exact I.
  - change (OperandFree scratch (RM (match lookupAlloc n (allocation c) with Some r=>Reg r|None=>Mem (slot RSP (8*BinInt.Z.of_nat n)) end))).
    destruct (lookupAlloc n (allocation c)) as [r|] eqn:E.
    + exact (proj1 (@allocation_reserved c Good n r E)).
    + change (~scratch RSP /\ True); unfold scratch; intuition discriminate.
  - change (~scratch R15 /\ True); unfold scratch; intuition discriminate.
  - change (~scratch R15 /\ True); unfold scratch; intuition discriminate.
  - change (~scratch R15 /\ True); unfold scratch; intuition discriminate.
Qed.
Lemma block_operand_rax_free c e : AllocationGood c -> OperandFree (oneReg RAX) (opnd c e).
Proof. intro Good; eapply operandFree_mono with (B:=scratch); [intros r R; left; exact R|apply block_operand_scratch_free,Good]. Qed.
Lemma block_operand_no_error e l : isBlockOperand e=true -> exists v,AguaL.evalE e l=AguaL.Ok v.
Proof. destruct e; cbn [isBlockOperand AguaL.evalE]; try discriminate; intros; eexists; reflexivity. Qed.
Print Assumptions block_operand_value.
End AguaLBulkOperands.
