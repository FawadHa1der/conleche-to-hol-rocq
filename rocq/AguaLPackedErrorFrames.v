(** Full packed-store failures preserve all bytes outside temporary spills. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64ExitHoare
  AguaL AguaLTemps AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts AguaLExprBinary AguaLExprContract AguaLBoundsOnly
  AguaLCompileContext AguaLCompileStmt AguaLEvalStore AguaLByteCommand AguaLStoreSuffix AguaLHeapWrites AguaLPackedStoreSuffix.
Import ListNotations X64Words X64 X64Hoare X64Frames X64ExitHoare
  AguaLTemps AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts AguaLExprBinary AguaLExprContract AguaLBoundsOnly
  AguaLCompileContext AguaLCompileStmt AguaLEvalStore AguaLByteCommand AguaLStoreSuffix AguaLHeapWrites AguaLPackedStoreSuffix.
Open Scope Z_scope.
Set Implicit Arguments.
From ConLeche Require Import X64FrameExit AguaLPackedCommand AguaLPackedStoreErrorFrames AguaLEvalStoreFrames.
Import X64FrameExit AguaLPackedCommand AguaLPackedStoreErrorFrames AguaLEvalStoreFrames.
Module AguaLPackedErrorFrames.
Theorem compile_st32t_error_frame c w l d path a tier i e u budget p run err :
  AguaL.evalE tier l=AguaL.Ok u -> AguaL.step p run (AguaL.St32T a tier i e) l=AguaL.Error err ->
  PackedPre c w l d a tier i e u budget ->
  err=AguaL.OutOfBounds /\ FrameExits (compileS c path (AguaL.St32T a tier i e)) "ca_error"%string (pairRegion c d i e) d.
Proof.
  intros ET Error P; cbn [AguaL.step] in Error; rewrite ET in Error; cbn [AguaL.bind] in Error.
  change (err=AguaL.OutOfBounds /\ FrameExits (compilePackedStore c a tier i e) "ca_error"%string (pairRegion c d i e) d).
  rewrite compilePackedStore_factor; destruct (AguaL.evalE i l) as [j|ei] eqn:EI.
  - destruct (AguaL.evalE e l) as [v|ee] eqn:EV.
    + cbn [AguaL.bind] in Error; destruct (U j/2 <? Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))) eqn:B;
        [discriminate|]. inversion Error; subst err; split; [reflexivity|].
      assert (Bound : 2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U j).
      { apply Z.ltb_ge in B; pose proof (Z.div_mod (U j) 2 ltac:(lia)); pose proof (Z.mod_pos_bound (U j) 2 ltac:(lia)); lia. }
      eapply frame_exits_prefix; [exact (@evalStore_correct c w l i e d j v budget EI EV (packed_pair P))|].
      intros mid Pair; split; [exact (pair_frame Pair)|]. eapply packed_tail_error_frame;
        [eapply wordFacts_frame; [exact (packed_array P)|exact (packed_array_safe P)|exact (pair_frame Pair)]|
         exact (packed_layout P)|exact (packed_simple P)| | |exact ET|rewrite (pair_index Pair); exact Bound].
      * eapply facts_simple; [eapply facts_frame; [exact (packed_source P)|exact (packed_source_safe P)|exact (pair_frame Pair)]|
          exact (packed_simple P)|exact ET].
      * eapply cachedTier_frame; [exact (pre_cached (packed_pair P))|exact (pair_frame Pair)].
    + inversion Error; subst err; split; [eapply evalE_error_is_bounds; exact EV|].
      apply frame_exits_suffix; eapply evalStore_error_frame; [rewrite EI,EV; reflexivity|exact (packed_pair P)].
  - inversion Error; subst err; split; [eapply evalE_error_is_bounds; exact EI|].
    apply frame_exits_suffix; eapply evalStore_error_frame; [rewrite EI; reflexivity|exact (packed_pair P)].
Qed.
Print Assumptions compile_st32t_error_frame.
End AguaLPackedErrorFrames.
