(** Actual WF and finite local/table contents imply each simple operand
    observation. In particular, this does not quantify over unused locals
    or descriptors outside the table. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words X64 AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLHeapView AguaLExprFacts
  AguaLLocalTarget AguaLLocalState AguaLTable AguaLCompilerWF AguaLTableState.
Import ListNotations X64Words X64 AguaLCompilerLeaf AguaLOperands AguaLLeafObservation
  AguaLTemps AguaLCompileExpr AguaLCompileContext AguaLHeapView AguaLExprFacts
  AguaLLocalTarget AguaLLocalState AguaLTable AguaLCompilerWF AguaLTableState.
Set Implicit Arguments.
Module AguaLWFLeaf.
Theorem simpleWF_facts c t w l d e : TableState c t w l d -> LocalsAt c l d ->
  exprWF (localsCount c) t e=true -> isSimple e=true -> LeafFacts (exprContext c) l d e.
Proof.
  intros State Locals WF Simple v Eval; destruct e; cbn [isSimple] in Simple; try discriminate;
    cbn [AguaL.evalE] in Eval; inversion Eval; subst v; cbn [exprWF] in WF.
  - exists (Imm (S w0)); split; [reflexivity|cbn [operandValue]; rewrite word_signed_roundtrip; reflexivity].
  - exists (RM (localRM c n)); split; [reflexivity|apply Locals; apply Nat.ltb_lt,WF].
  - exists (RM (Mem (slot R15 (tByteLength (tab c) n)))); split; [reflexivity|].
    change (option_map W (load 8 (dmem d) (descriptor d (bytesLength (exprContext c) n)))=Some (AguaL.len8 (AguaL.heap l) n)).
    rewrite (byteLengthReads (table_bytes State n WF)); reflexivity.
  - exists (RM (Mem (slot R15 (tWordLength (tab c) (AguaL.tier0 n))))); split; [reflexivity|].
    change (option_map W (load 8 (dmem d) (descriptor d (wordsLength (exprContext c) (AguaL.tier0 n))))=Some (AguaL.len64 (AguaL.heap l) (AguaL.tier0 n))).
    rewrite (wordLengthReads (table_words State (AguaL.tier0 n) WF)); reflexivity.
  - exists (RM (Mem (slot R15 (tGlobal (tab c) n)))); split; [reflexivity|].
    change (option_map W (load 8 (dmem d) (descriptor d (tGlobal (tab c) n)))=Some (AguaL.globals (AguaL.heap l) n)).
    rewrite (table_projection State); change (option_map W (load 8 (dmem d) (descriptor d (globOff t n)))=Some (AguaL.globals (AguaL.heap l) n)).
    apply Nat.ltb_lt in WF; rewrite (table_globals State WF); cbn [option_map]; rewrite W_U; reflexivity.
Qed.
Print Assumptions simpleWF_facts.
End AguaLWFLeaf.
