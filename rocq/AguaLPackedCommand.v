(** Full St32T command simulation, including source half-word replacement,
    preservation of adjacent bytes, all tier selectors, and bounds errors. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64Frames X64ExitHoare
  AguaL AguaLTemps AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts AguaLExprBinary AguaLExprContract AguaLBoundsOnly
  AguaLCompileContext AguaLCompileStmt AguaLEvalStore AguaLByteCommand AguaLStoreSuffix AguaLHeapWrites AguaLPackedStoreSuffix.
Import ListNotations X64Words X64 X64Hoare X64Frames X64ExitHoare
  AguaLTemps AguaLCompileExpr AguaLHeapView AguaLTier AguaLExprFacts AguaLExprBinary AguaLExprContract AguaLBoundsOnly
  AguaLCompileContext AguaLCompileStmt AguaLEvalStore AguaLByteCommand AguaLStoreSuffix AguaLHeapWrites AguaLPackedStoreSuffix.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLPackedCommand.
Record PackedPre c w l d a tier i e u budget : Prop := {
  packed_pair : PairPre c w l d i e budget;
  packed_simple : isSimple tier=true;
  packed_source : Facts (exprContext c) w l d tier;
  packed_source_safe : Safe (exprContext c) w l d tier (pairRegion c d i e);
  packed_layout : PackedLayout (exprContext c) a tier;
  packed_array : WordFacts (exprContext c) w l d (AguaL.tierA a u);
  packed_array_safe : WordSafe (exprContext c) w l d (AguaL.tierA a u) (pairRegion c d i e)
}.
Definition packedRegion w a u j := region (targetWord PackedStore (wordBase w (AguaL.tierA a u)) j) 4.
Definition PackedSeparated c w d a u j :=
  wordSafe (packedRegion w a u j) (descriptor d (wordsLength (exprContext c) (AguaL.tierA a u))) /\
  wordSafe (packedRegion w a u j) (descriptor d (halvesLength (exprContext c) (AguaL.tierA a u))) /\
  wordSafe (packedRegion w a u j) (descriptor d (wordsBase (exprContext c) (AguaL.tierA a u))).
Record PackedResult c w l d a i e u j v t : Prop := {
  packed_result_array : WordFacts (exprContext c) w (AguaL.setHeap l (AguaL.set32 (AguaL.heap l) (AguaL.tierA a u) j v)) t (AguaL.tierA a u);
  packed_result_frame : Frame (union (pairRegion c d i e) (packedRegion w a u j)) d t
}.
Theorem compile_st32t_correct c w l d path a tier i e u j v budget :
  AguaL.evalE tier l=AguaL.Ok u -> AguaL.evalE i l=AguaL.Ok j -> AguaL.evalE e l=AguaL.Ok v ->
  U j<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u))) ->
  PackedPre c w l d a tier i e u budget -> PackedSeparated c w d a u j ->
  Triple (compileS c path (AguaL.St32T a tier i e)) (fun t=>t=d) (fun t=>PackedResult c w l d a i e u j v t).
Proof.
  intros ET EI EV Bound P [SL [SH SB]].
  change (Triple (compilePackedStore c a tier i e) (fun t=>t=d) (fun t=>PackedResult c w l d a i e u j v t)).
  rewrite compilePackedStore_factor; eapply AguaLGenContract.AguaLGenContract.triple_bind;
    [exact (@evalStore_correct c w l i e d j v budget EI EV (packed_pair P))|].
  intros mid Pair; pose proof (wordFacts_frame (packed_array P) (packed_array_safe P) (pair_frame Pair)) as MidWords.
  destruct (getZ_exists_bound (AguaL.words (AguaL.heap l) (AguaL.tierA a u)) (i:=U j/2)
    (@packed_index_bound (AguaL.words (AguaL.heap l) (AguaL.tierA a u)) j Bound)) as [old Old].
  eapply triple_weaken with (Q:=fun t=>StoreOutcome PackedStore (wordBase w (AguaL.tierA a u)) mid t);
    [intros t Eq; exact Eq| |eapply packed_tail_correct;
      [exact MidWords|exact (packed_layout P)|exact (packed_simple P)| | |exact ET|rewrite (pair_index Pair); exact Bound]].
  - intros out Store; constructor.
    + eapply packedFacts_stored; [exact MidWords|exact (pair_index Pair)|exact (pair_value Pair)|exact Old|exact Store| | |].
      * rewrite (descriptor_frame _ (pair_frame Pair)); exact SL.
      * rewrite (descriptor_frame _ (pair_frame Pair)); exact SH.
      * rewrite (descriptor_frame _ (pair_frame Pair)); exact SB.
    + pose proof (stored_scratch Store) as F; rewrite (pair_index Pair) in F; eapply frame_trans; [exact (pair_frame Pair)|exact F].
  - eapply facts_simple; [eapply facts_frame; [exact (packed_source P)|exact (packed_source_safe P)|exact (pair_frame Pair)]|
      exact (packed_simple P)|exact ET].
  - eapply cachedTier_frame; [exact (pre_cached (packed_pair P))|exact (pair_frame Pair)].
Qed.
Theorem compile_st32t_error c w l d path a tier i e u budget p run err :
  AguaL.evalE tier l=AguaL.Ok u -> AguaL.step p run (AguaL.St32T a tier i e) l=AguaL.Error err ->
  PackedPre c w l d a tier i e u budget ->
  err=AguaL.OutOfBounds /\ Exits (compileS c path (AguaL.St32T a tier i e)) "ca_error"%string (fun t=>t=d).
Proof.
  intros ET Error P; cbn [AguaL.step] in Error; rewrite ET in Error; cbn [AguaL.bind] in Error.
  change (err=AguaL.OutOfBounds /\ Exits (compilePackedStore c a tier i e) "ca_error"%string (fun t=>t=d)).
  rewrite compilePackedStore_factor; destruct (AguaL.evalE i l) as [j|ei] eqn:EI.
  - destruct (AguaL.evalE e l) as [v|ee] eqn:EV.
    + cbn [AguaL.bind] in Error; destruct (U j/2 <? Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))) eqn:B;
        [discriminate|]. inversion Error; subst err; split; [reflexivity|].
      assert (Bound : 2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a u)))<=U j).
      { apply Z.ltb_ge in B; pose proof (Z.div_mod (U j) 2 ltac:(lia)); pose proof (Z.mod_pos_bound (U j) 2 ltac:(lia)); lia. }
      eapply exits_prefix; [exact (@evalStore_correct c w l i e d j v budget EI EV (packed_pair P))|].
      intros mid Pair; eapply packed_tail_error;
        [eapply wordFacts_frame; [exact (packed_array P)|exact (packed_array_safe P)|exact (pair_frame Pair)]|
         exact (packed_layout P)|exact (packed_simple P)| | |exact ET|rewrite (pair_index Pair); exact Bound].
      * eapply facts_simple; [eapply facts_frame; [exact (packed_source P)|exact (packed_source_safe P)|exact (pair_frame Pair)]|
          exact (packed_simple P)|exact ET].
      * eapply cachedTier_frame; [exact (pre_cached (packed_pair P))|exact (pair_frame Pair)].
    + inversion Error; subst err; split; [eapply evalE_error_is_bounds; exact EV|].
      apply exits_suffix; eapply evalStore_error; [rewrite EI,EV; reflexivity|exact (packed_pair P)].
  - inversion Error; subst err; split; [eapply evalE_error_is_bounds; exact EI|].
    apply exits_suffix; eapply evalStore_error; [rewrite EI; reflexivity|exact (packed_pair P)].
Qed.
Print Assumptions compile_st32t_correct.
Print Assumptions compile_st32t_error.
End AguaLPackedCommand.
