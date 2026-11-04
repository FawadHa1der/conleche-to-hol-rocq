(** Both optimized word-store paths retain their exact failure register frame. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegisterExit AguaL AguaLCompilerLeaf AguaLCompileExpr
  AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLExprFacts AguaLErrorFacts AguaLByteCommand
  AguaLGen AguaLGenContract AguaLGenArray AguaLGenTableRead AguaLGenFramedErrorContract AguaLGenAnalysisRules
  AguaLCompileContext AguaLCompileStores AguaLGenStoreValue AguaLWordStorePrimitive
  AguaLGenStore AguaLGenStoreErrorFrames AguaLGenTableStoreIndex AguaLGenTableStoreErrorFrames.
Import ListNotations X64Words X64 X64Hoare X64RegisterExit AguaLCompilerLeaf AguaLCompileExpr
  AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLExprFacts AguaLErrorFacts AguaLByteCommand
  AguaLGen AguaLGenContract AguaLGenArray AguaLGenFramedErrorContract AguaLGenAnalysisRules
  AguaLCompileContext AguaLCompileStores AguaLGenStoreValue AguaLWordStorePrimitive
  AguaLGenStore AguaLGenStoreErrorFrames AguaLGenTableStoreIndex AguaLGenTableStoreErrorFrames.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenWordStoreFrames.
Theorem genSt64_error_frame c w l a i e d code : genSt64 c a i e=Some code ->
  PoolPre c w l d i (pool c) -> PoolPre c w l d e (pool c) ->
  Layouts (exprContext c) i -> Layouts (exprContext c) e -> WordFacts (exprContext c) w l d (AguaL.tier0 a) ->
  Analysis (genContext c) l ->
  (forall j v,AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
    Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))<=U j) ->
  RegExits code "ca_error"%string (fun r=>In r (pool c)) d.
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
Print Assumptions genSt64_error_frame.
End AguaLGenWordStoreFrames.
