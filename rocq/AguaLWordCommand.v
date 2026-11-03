(** Full St64 lowering: optimized selectors and fallback evaluation share a
    source-array result and a precise register/memory frame. Source failures
    follow the emitted ca_error control-flow edge in every selected path. *)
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
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLWordCommand.
Record WordPre c w l d a i e budget : Prop := {
  word_pair : PairPre c w l d i e budget;
  word_index_pool : PoolPre c w l d i (pool c);
  word_value_pool : PoolPre c w l d e (pool c);
  word_array : WordFacts (exprContext c) w l d (AguaL.tier0 a);
  word_array_safe : WordSafe (exprContext c) w l d (AguaL.tier0 a) (pairRegion c d i e)
}.
Definition wordRegion w a j := region (W (U (wordBase w (AguaL.tier0 a))+8*U j)) 8.
Definition WordSeparated c w d a j :=
  wordSafe (wordRegion w a j) (descriptor d (tWordLength (tab c) (AguaL.tier0 a))) /\
  wordSafe (wordRegion w a j) (descriptor d (tHalfLength (tab c) (AguaL.tier0 a))) /\
  wordSafe (wordRegion w a j) (descriptor d (tWordBase (tab c) (AguaL.tier0 a))).
Definition wordRegisters c := regUnion (fun r=>In r (pool c)) scratch.
Record WordResult c w l d a i e j v t : Prop := {
  word_result_array : WordFacts (exprContext c) w (AguaL.setHeap l (AguaL.set64 (AguaL.heap l) (AguaL.tier0 a) j v)) t (AguaL.tier0 a);
  word_result_frame : FullFrame (wordRegisters c) (union (pairRegion c d i e) (wordRegion w a j)) d t
}.
Theorem compile_st64_correct c w l d path a i e j v budget :
  AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
  U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a))) ->
  WordPre c w l d a i e budget -> WordSeparated c w d a j ->
  Triple (compileS c path (AguaL.St64 a i e)) (fun t=>t=d) (fun t=>WordResult c w l d a i e j v t).
Proof.
  intros I E Bound P [SL [SH SB]]; destruct (pre_layouts (word_pair P)) as [LI LE].
  change (Triple (compileWordStore c a i e) (fun t=>t=d) (fun t=>WordResult c w l d a i e j v t)).
  unfold compileWordStore; destruct (genSt64 c a i e) as [code|] eqn:Gen.
  - eapply triple_weaken; [intros t Eq; exact Eq| |eapply genSt64_correct;
      [exact Gen|exact I|exact E|exact (word_index_pool P)|exact (word_value_pool P)|exact LI|exact LE|exact (word_array P)|exact Bound]].
    intros out Store; constructor.
    + eapply wordFacts_full_stored with (A:=fun r=>In r (pool c)); [exact (word_array P)|exact (pool_table (word_index_pool P))|
        pose proof (U_range j); lia|exact Store|exact SL|exact SH|exact SB].
    + eapply full_weaken; [intros r R; left; exact R|intros q Q; right; exact Q|exact (word_store_frame Store)].
  - change (Triple (evalStore c i e++checkedStore WordStore (slot R15 (tWordLength (tab c) (AguaL.tier0 a)))
        (slot R15 (tWordBase (tab c) (AguaL.tier0 a)))) (fun t=>t=d) (fun t=>WordResult c w l d a i e j v t)).
    eapply AguaLGenContract.triple_bind; [exact (@evalStore_correct c w l i e d j v budget I E (word_pair P))|].
    intros mid Pair; pose proof (wordFacts_frame (word_array P) (word_array_safe P) (pair_frame Pair)) as MidWords.
    destruct (getZ_exists_bound (AguaL.words (AguaL.heap l) (AguaL.tier0 a)) (i:=U j)
      ltac:(pose proof (U_range j); lia)) as [old Old].
    assert (Owned : load 8 (dmem mid) (targetWord WordStore (wordBase w (AguaL.tier0 a)) (regs mid RAX))=Some (U old)).
    { rewrite (pair_index Pair),target_word; eapply word_array_read; [exact (wordContents MidWords)|exact Old]. }
    eapply triple_weaken with (Q:=fun t=>StoreOutcome WordStore (wordBase w (AguaL.tier0 a)) mid t); [intros t Eq; exact Eq| |].
    + intros out Store; constructor.
      * eapply wordFacts_stored; [exact MidWords|exact (pair_index Pair)|exact (pair_value Pair)|pose proof (U_range j); lia|exact Store| | |].
        -- change (wordSafe (wordRegion w a j) (descriptor mid (tWordLength (tab c) (AguaL.tier0 a))));
             rewrite (descriptor_frame _ (pair_frame Pair)); exact SL.
        -- change (wordSafe (wordRegion w a j) (descriptor mid (tHalfLength (tab c) (AguaL.tier0 a))));
             rewrite (descriptor_frame _ (pair_frame Pair)); exact SH.
        -- change (wordSafe (wordRegion w a j) (descriptor mid (tWordBase (tab c) (AguaL.tier0 a))));
             rewrite (descriptor_frame _ (pair_frame Pair)); exact SB.
      * apply full_from_memory; [intros r R; right; exact R|].
        pose proof (stored_scratch Store) as SF; rewrite (pair_index Pair) in SF.
        eapply frame_trans; [exact (pair_frame Pair)|exact SF].
    + eapply checkedStore_correct; [exact (wordLengthReads MidWords)|pose proof (wordLengthFits MidWords); unfold wordModulus in *; lia|
        rewrite (pair_index Pair); exact Bound|exact (wordBaseReads MidWords)|exact Owned].
Qed.
Theorem compile_st64_error c w l d path a i e budget p run err :
  AguaL.step p run (AguaL.St64 a i e) l=AguaL.Error err -> WordPre c w l d a i e budget ->
  Analysis (genContext c) l ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.St64 a i e)) "ca_error"%string (fun t=>t=d).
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
  split; [exact Err|]. change (Exits (compileWordStore c a i e) "ca_error"%string (fun t=>t=d)).
  unfold compileWordStore; destruct (genSt64 c a i e) as [code|] eqn:Gen.
  - eapply genSt64_error; [exact Gen|exact (word_index_pool P)|exact (word_value_pool P)|exact LI|exact LE|
      exact (word_array P)|exact Analysis|exact Failure].
  - change (Exits (evalStore c i e++checkedStore WordStore (slot R15 (tWordLength (tab c) (AguaL.tier0 a)))
        (slot R15 (tWordBase (tab c) (AguaL.tier0 a)))) "ca_error"%string (fun t=>t=d)).
    destruct (AguaL.evalE i l) as [j|ei] eqn:I; [destruct (AguaL.evalE e l) as [v|ee] eqn:E|].
    + eapply exits_prefix; [exact (@evalStore_correct c w l i e d j v budget I E (word_pair P))|].
      intros mid Pair; pose proof (wordFacts_frame (word_array P) (word_array_safe P) (pair_frame Pair)) as MidWords.
      eapply checkedStore_error; [exact (wordLengthReads MidWords)|pose proof (wordLengthFits MidWords); unfold wordModulus in *; lia|
        rewrite (pair_index Pair); apply (Failure j v); reflexivity].
    + apply exits_suffix; eapply evalStore_error; [rewrite I,E; reflexivity|exact (word_pair P)].
    + apply exits_suffix; eapply evalStore_error; [rewrite I; reflexivity|exact (word_pair P)].
Qed.
Print Assumptions compile_st64_correct.
Print Assumptions compile_st64_error.
End AguaLWordCommand.
