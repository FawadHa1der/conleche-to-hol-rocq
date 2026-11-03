(** The actual genSt64 entry point, selecting table-relative or loaded-base
    stores. Source array ownership and the proved bounds analysis discharge
    the instruction-level contracts on both success and error. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64ExitHoare AguaL AguaLCompilerLeaf AguaLCompileExpr
  AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLExprFacts AguaLErrorFacts AguaLByteCommand
  AguaLGen AguaLGenContract AguaLGenArray AguaLGenTableRead AguaLGenErrorContract AguaLGenAnalysisRules
  AguaLCompileContext AguaLCompileStores AguaLGenStoreValue AguaLWordStorePrimitive
  AguaLGenStore AguaLGenStoreErrors AguaLGenTableStoreIndex AguaLGenTableStoreErrors.
Import ListNotations X64Words X64 X64Hoare X64ExitHoare AguaLCompilerLeaf AguaLCompileExpr
  AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLExprFacts AguaLErrorFacts AguaLByteCommand
  AguaLGen AguaLGenContract AguaLGenArray AguaLGenErrorContract AguaLGenAnalysisRules
  AguaLCompileContext AguaLCompileStores AguaLGenStoreValue AguaLWordStorePrimitive
  AguaLGenStore AguaLGenStoreErrors AguaLGenTableStoreIndex AguaLGenTableStoreErrors.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenWordStore.
Lemma table_target_base d off j bp : bp=descriptor d (Z.of_nat off) -> tableTarget d off j=W (U bp+8*U j).
Proof.
  intro Base; rewrite <-(table_const_address d off j),AguaLGenTableRead.table_constant_address,<-Base.
  unfold readAddress; cbn [readScale readDisp scaleZ]; rewrite Z.add_0_r; reflexivity.
Qed.
Theorem genSt64_correct c w l a i e d j v code :
  genSt64 c a i e=Some code -> AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
  PoolPre c w l d i (pool c) -> PoolPre c w l d e (pool c) ->
  Layouts (exprContext c) i -> Layouts (exprContext c) e -> WordFacts (exprContext c) w l d (AguaL.tier0 a) ->
  U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a))) ->
  Triple code (fun t=>t=d)
    (fun t=>WordStoreResult (fun r=>In r (pool c)) d (W (U (wordBase w (AguaL.tier0 a))+8*U j)) v t).
Proof.
  intros Code EI EV PI PV LI LV Words Bound.
  assert (Fit : 0<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))<wordModulus)
    by (pose proof (wordLengthFits Words); unfold wordModulus in *; lia).
  destruct (getZ_exists_bound (AguaL.words (AguaL.heap l) (AguaL.tier0 a)) (i:=U j)
    ltac:(pose proof (U_range j); lia)) as [old Old].
  assert (Owned : exists old,load 8 (dmem d) (W (U (wordBase w (AguaL.tier0 a))+8*U j))=Some old).
  { exists (U old); eapply word_array_read; [exact (wordContents Words)|exact Old]. }
  unfold genSt64 in Code; destruct (tRelative (tab c) (AguaL.tier0 a)) as [off|] eqn:Rel.
  - assert (Base : wordBase w (AguaL.tier0 a)=descriptor d (Z.of_nat off))
      by (apply (pool_relative PI); exact Rel).
    rewrite <-(@table_target_base d off j (wordBase w (AguaL.tier0 a)) Base) in Owned |- *; eapply genStT_correct;
      [exact Code|exact EI|exact EV|exact PI|exact PV|exact LI|exact LV|apply slot_table_free; exact (pool_table PI)|
       exact (wordLengthReads Words)|exact Fit|exact Bound|exact Owned].
  - eapply genSt_correct;
      [exact Code|exact EI|exact EV|exact PI|exact PV|exact LI|exact LV|apply slot_table_free; exact (pool_table PI)|
       apply slot_table_free; exact (pool_table PI)|exact (wordLengthReads Words)|exact Fit|exact Bound|
       exact (wordBaseReads Words)|exact Owned].
Qed.
Theorem genSt64_error c w l a i e d code : genSt64 c a i e=Some code ->
  PoolPre c w l d i (pool c) -> PoolPre c w l d e (pool c) ->
  Layouts (exprContext c) i -> Layouts (exprContext c) e -> WordFacts (exprContext c) w l d (AguaL.tier0 a) ->
  Analysis (genContext c) l ->
  (forall j v,AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
    Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))<=U j) ->
  Exits code "ca_error"%string (fun t=>t=d).
Proof.
  intros Code PI PV LI LV Words Analysis Failure.
  assert (Fit : 0<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))<wordModulus)
    by (pose proof (wordLengthFits Words); unfold wordModulus in *; lia).
  pose proof (analysis_minimum Analysis (AguaL.tier0 a)) as Min.
  assert (Skip : forall j,AguaL.evalE i l=AguaL.Ok j ->
    checkWord (genContext c) (AguaL.tier0 a) i (tMinimum (tab c) (AguaL.tier0 a))=false ->
    U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))).
  { intros j EI Check; eapply analysis_word; [exact Analysis|exact Min|exact Check|exact EI]. }
  unfold genSt64 in Code; destruct (tRelative (tab c) (AguaL.tier0 a)).
  - eapply genStT_error; [exact Code|exact PI|exact PV|exact LI|exact LV|exact Analysis|
      apply slot_table_free; exact (pool_table PI)|exact (wordLengthReads Words)|exact Fit|exact Min|exact Failure|exact Skip].
  - eapply genSt_error; [exact Code|exact PI|exact PV|exact LI|exact LV|exact Analysis|
      apply slot_table_free; exact (pool_table PI)|exact (wordLengthReads Words)|exact Fit|exact Min|exact Failure|exact Skip].
Qed.
Print Assumptions genSt64_correct.
Print Assumptions genSt64_error.
End AguaLGenWordStore.
