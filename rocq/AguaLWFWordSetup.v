(** WF supplies the complete word-copy setup observations. Plain arrays
    need only their own descriptor; tiered arrays obtain the adjacent pair
    from the checked table, matching the exact emitted prefix. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import AguaL AguaLCompileExpr AguaLCompileContext AguaLHeapView AguaLLocalState AguaLBulkDescriptor
  AguaLCopy64Errors AguaLTable AguaLTableFacts AguaLCompilerWF AguaLTableState AguaLWFBulkInputs.
Import ListNotations AguaLCompileExpr AguaLCompileContext AguaLHeapView AguaLLocalState AguaLBulkDescriptor
  AguaLCopy64Errors AguaLTable AguaLTableFacts AguaLCompilerWF AguaLTableState AguaLWFBulkInputs.
Set Implicit Arguments.
Module AguaLWFWordSetup.
Theorem warrWF_layout c t nl a : tab c=projectTable t -> warrWF nl t a=true -> WarrLayout c a.
Proof.
  intros Table WF; destruct a; [exact I|]. cbn [warrWF] in WF; rewrite !andb_true_iff in WF.
  eapply table_tier_layout; [exact Table|exact (proj1 (proj1 WF))].
Qed.
Theorem wordWF_inputs c t w l d a i n : TableState c t w l d -> LocalsAt c l d ->
  warrWF (localsCount c) t a=true -> operandWF (localsCount c) t i=true -> operandWF (localsCount c) t n=true ->
  exists selected index count,AguaL.evalWarr a l=AguaL.Ok selected /\
    AguaL.evalE i l=AguaL.Ok index /\ AguaL.evalE n l=AguaL.Ok count /\
    WordSetupInputs c w l d a i n selected index count.
Proof.
  intros State Locals Array I N; destruct (@warrWF_value c t w l d a State Locals Array) as [selected [AE [AR Domain]]].
  destruct (@operandWF_value c t w l d i State Locals I) as [index [IE IR]].
  destruct (@operandWF_value c t w l d n State Locals N) as [count [NE NR]].
  exists selected,index,count; split; [exact AE|split; [exact IE|split; [exact NE|constructor]]].
  - exact AR.
  - eapply warrWF_layout; [exact (table_projection State)|exact Array].
  - exact (table_words State selected Domain).
  - exact (proj1 (@operandWF_parts _ _ _ I)).
  - exact IR.
  - exact (proj1 (@operandWF_parts _ _ _ N)).
  - exact NR.
Qed.
Print Assumptions wordWF_inputs.
End AguaLWFWordSetup.
