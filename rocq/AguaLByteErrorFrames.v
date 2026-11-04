(** Full St8 failures retain the physical frame: operand failure and the
    actual bounds guard both protect all memory outside temporary spills. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64FrameExit AguaL AguaLCompilerLeaf AguaLCompileExpr
  AguaLCompileContext AguaLCompileStmt AguaLHeapView AguaLBoundsOnly AguaLEvalStore AguaLByteCommand
  AguaLStoreSuffix AguaLStoreErrorFrames AguaLEvalStoreFrames.
Import X64Words X64 X64Frames X64FrameExit AguaLCompilerLeaf AguaLCompileExpr
  AguaLCompileContext AguaLCompileStmt AguaLHeapView AguaLBoundsOnly AguaLEvalStore AguaLByteCommand
  AguaLStoreSuffix AguaLStoreErrorFrames AguaLEvalStoreFrames.
Set Implicit Arguments.
Module AguaLByteErrorFrames.
Theorem compile_st8_error_frame c w l d path a i e budget p run err :
  AguaL.step p run (AguaL.St8 a i e) l=AguaL.Error err -> BytePre c w l d a i e budget ->
  err=AguaL.OutOfBounds /\ FrameExits (compileS c path (AguaL.St8 a i e)) "ca_error"%string (pairRegion c d i e) d.
Proof.
  intros Error [P [Bytes Safe]]; cbn [AguaL.step] in Error.
  change (err=AguaL.OutOfBounds /\ FrameExits (evalStore c i e++checkedStore ByteStore (slot R15 (tByteLength (tab c) a))
    (slot R15 (tByteBase (tab c) a))) "ca_error"%string (pairRegion c d i e) d).
  destruct (AguaL.evalE i l) as [j|ei] eqn:I.
  - destruct (AguaL.evalE e l) as [v|ee] eqn:E.
    + cbn [AguaL.bind] in Error; unfold AguaL.bound in Error.
      destruct (U j <? Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a))) eqn:Bound; [discriminate|].
      inversion Error; subst err; split; [reflexivity|].
      eapply frame_exits_prefix; [exact (@evalStore_correct c w l i e d j v budget I E P)|].
      intros mid Pair; pose proof (byteFacts_frame Bytes Safe (pair_frame Pair)) as MidBytes.
      split; [exact (pair_frame Pair)|].
      eapply checkedStore_error_frame; [exact (byteLengthReads MidBytes)|pose proof (byteLengthFits MidBytes); lia|].
      rewrite (pair_index Pair); apply Z.ltb_ge,Bound.
    + cbn [AguaL.bind] in Error; inversion Error; subst err; split; [eapply evalE_error_is_bounds,E|].
      apply frame_exits_suffix; eapply evalStore_error_frame; [rewrite I,E; reflexivity|exact P].
  - cbn [AguaL.bind] in Error; inversion Error; subst err; split; [eapply evalE_error_is_bounds,I|].
    apply frame_exits_suffix; eapply evalStore_error_frame; [rewrite I; reflexivity|exact P].
Qed.
Print Assumptions compile_st8_error_frame.
End AguaLByteErrorFrames.
