(** Complete optimized and fallback St64 error correspondence retains exact pool and temporary frames. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLArrayMemory AguaLHeapView AguaLErrorFacts AguaLBoundsOnly
  AguaLExprContract AguaLGenContract AguaLGenErrorContract AguaLGenStoreValue
  AguaLCompileContext AguaLCompileStores AguaLCompileStmt AguaLStoreSuffix AguaLHeapWrites AguaLEvalStore
  AguaLByteCommand AguaLWordStorePrimitive AguaLWordHeapStore AguaLGenWordStore.
Import ListNotations X64Words X64 X64Hoare X64Frames X64RegFrame X64FullFrame X64ExitHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLArrayMemory AguaLHeapView AguaLErrorFacts AguaLBoundsOnly
  AguaLExprContract AguaLGenErrorContract AguaLGenStoreValue
  AguaLCompileContext AguaLCompileStores AguaLCompileStmt AguaLStoreSuffix AguaLHeapWrites AguaLEvalStore
  AguaLByteCommand AguaLWordStorePrimitive AguaLWordHeapStore AguaLGenWordStore.
From ConLeche Require Import X64FrameExit X64FullExit AguaLWordCommand AguaLDirectReturnFacts AguaLGenWordStoreFrames AguaLEvalStoreFrames AguaLStoreErrorFrames.
Import X64FrameExit X64FullExit AguaLWordCommand AguaLDirectReturnFacts AguaLGenWordStoreFrames AguaLEvalStoreFrames AguaLStoreErrorFrames.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLWordErrorFrames.
Theorem compile_st64_error_frame c w l d path a i e budget p run err :
  AguaL.step p run (AguaL.St64 a i e) l=AguaL.Error err -> WordPre c w l d a i e budget ->
  Analysis (genContext c) l ->
  err=AguaL.OutOfBounds /\ FullExits (compileS c path (AguaL.St64 a i e)) "ca_error"%string (fun r=>In r (pool c)) (pairRegion c d i e) d.
Proof.
  intros Error P Analysis; destruct (pre_layouts (word_pair P)) as [LI LE].
  assert (Failure : forall j v,AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
    Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))<=U j).
  { intros j v I E; cbn [AguaL.step] in Error; rewrite I,E in Error; cbn [AguaL.bind] in Error.
    unfold AguaL.bound in Error; destruct (U j <? Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))) eqn:B;
      [discriminate|apply Z.ltb_ge,B]. }
  assert (Err : err=AguaL.OutOfBounds).
  { cbn [AguaL.step] in Error; destruct (AguaL.evalE i l) as [j|ei] eqn:I.
    - destruct (AguaL.evalE e l) as [v|ee] eqn:E.
      + cbn [AguaL.bind] in Error; destruct (AguaL.bound j (AguaL.words (AguaL.heap l) (AguaL.tier0 a))); [discriminate|congruence].
      + inversion Error; subst err; eapply evalE_error_is_bounds; exact E.
    - inversion Error; subst err; eapply evalE_error_is_bounds; exact I. }
  split; [exact Err|]. change (FullExits (compileWordStore c a i e) "ca_error"%string (fun r=>In r (pool c)) (pairRegion c d i e) d).
  unfold compileWordStore; destruct (genSt64 c a i e) as [code|] eqn:Gen.
  - apply full_exits_register; eapply genSt64_error_frame; [exact Gen|exact (word_index_pool P)|exact (word_value_pool P)|exact LI|exact LE|
      exact (word_array P)|exact Analysis|exact Failure].
  - apply full_exits_memory; [apply scratch_in_pool|].
    change (FrameExits (evalStore c i e++checkedStore WordStore (slot R15 (tWordLength (tab c) (AguaL.tier0 a)))
        (slot R15 (tWordBase (tab c) (AguaL.tier0 a)))) "ca_error"%string (pairRegion c d i e) d).
    destruct (AguaL.evalE i l) as [j|ei] eqn:I; [destruct (AguaL.evalE e l) as [v|ee] eqn:E|].
    + eapply frame_exits_prefix; [exact (@evalStore_correct c w l i e d j v budget I E (word_pair P))|].
      intros mid Pair; pose proof (wordFacts_frame (word_array P) (word_array_safe P) (pair_frame Pair)) as MidWords.
      split; [exact (pair_frame Pair)|].
      eapply checkedStore_error_frame; [exact (wordLengthReads MidWords)|pose proof (wordLengthFits MidWords); unfold wordModulus in *; lia|
        rewrite (pair_index Pair); apply (Failure j v); reflexivity].
    + apply frame_exits_suffix; eapply evalStore_error_frame; [rewrite I,E; reflexivity|exact (word_pair P)].
    + apply frame_exits_suffix; eapply evalStore_error_frame; [rewrite I; reflexivity|exact (word_pair P)].
Qed.
Print Assumptions compile_st64_error_frame.
End AguaLWordErrorFrames.
