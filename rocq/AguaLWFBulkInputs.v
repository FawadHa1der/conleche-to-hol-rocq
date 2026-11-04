(** Block operands and array selections are total under the actual WF gate.
    Their machine observations come from the shared table/local state. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLTemps AguaLLeafObservation AguaLCompileExpr AguaLCompileContext
  AguaLHeapView AguaLBulkOperands AguaLBulkDescriptor AguaLBulkByteSetup AguaLLocalState
  AguaLTable AguaLTableFacts AguaLCompilerWF AguaLTableState AguaLWFLeaf.
Import ListNotations AguaLTemps AguaLLeafObservation AguaLCompileExpr AguaLCompileContext
  AguaLHeapView AguaLBulkOperands AguaLBulkDescriptor AguaLBulkByteSetup AguaLLocalState
  AguaLTable AguaLTableFacts AguaLCompilerWF AguaLTableState AguaLWFLeaf.
Set Implicit Arguments.
Module AguaLWFBulkInputs.
Lemma block_operand_simple e : isBlockOperand e=true -> isSimple e=true.
Proof. destruct e; cbn [isBlockOperand isSimple]; auto. Qed.
Theorem operandWF_value c t w l d e : TableState c t w l d -> LocalsAt c l d ->
  operandWF (localsCount c) t e=true -> exists value,
    AguaL.evalE e l=AguaL.Ok value /\ Ready (leafContext (exprContext c)) e d value.
Proof.
  intros State Locals WF; destruct (@operandWF_parts _ _ _ WF) as [Block WFExpr].
  destruct (@block_operand_no_error e l Block) as [value Eval]; exists value; split; [exact Eval|].
  eapply simpleWF_facts; [exact State|exact Locals|exact WFExpr|apply block_operand_simple,Block|exact Eval].
Qed.
Theorem warrWF_value c t w l d a : TableState c t w l d -> LocalsAt c l d ->
  warrWF (localsCount c) t a=true -> exists selected,
    AguaL.evalWarr a l=AguaL.Ok selected /\ WarrInput c a d selected /\ dom64 t selected=true.
Proof.
  intros State Locals WF; destruct a as [a|a e]; cbn [warrWF] in WF.
  - exists (AguaL.tier0 a); split; [reflexivity|split; [reflexivity|exact WF]].
  - rewrite !andb_true_iff in WF; destruct WF as [[Dom Block] WF].
    destruct (@operandWF_value c t w l d e State Locals ltac:(unfold operandWF; apply andb_true_iff; auto)) as [value [Eval Ready]].
    exists (AguaL.tierA a value); split.
    + cbn [AguaL.evalWarr]; rewrite Eval; reflexivity.
    + split; [exists value; auto|apply table_tier_domain,Dom].
Qed.
Theorem byteWF_inputs c t w l d s i n : TableState c t w l d -> LocalsAt c l d ->
  byteSourceWF t s=true -> operandWF (localsCount c) t i=true -> operandWF (localsCount c) t n=true ->
  exists index count,AguaL.evalE i l=AguaL.Ok index /\ AguaL.evalE n l=AguaL.Ok count /\
    ByteSetupInputs c w l d s i n index count.
Proof.
  intros State Locals Source I N; destruct (@operandWF_value c t w l d i State Locals I) as [index [IE IR]].
  destruct (@operandWF_value c t w l d n State Locals N) as [count [NE NR]].
  exists index,count; split; [exact IE|split; [exact NE|constructor]].
  - eapply table_source; eauto.
  - exact (proj1 (@operandWF_parts _ _ _ I)).
  - exact IR.
  - exact (proj1 (@operandWF_parts _ _ _ N)).
  - exact NR.
Qed.
Print Assumptions warrWF_value.
Print Assumptions byteWF_inputs.
End AguaLWFBulkInputs.
