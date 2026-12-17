(** A property of a pointer travels with the IW list cell holding it.
    The proof follows the concrete iw_copy loop and sl_cons, generalizing
    AguaLPendingTempListScratchIwVector to arbitrary pointer properties. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord
  AguaLPendingBasisWidth AguaLPendingEnvPush AguaLPendingIwPrefix AguaLPendingIwWrites
  AguaCheckerSourcePart047.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLArenaPromotionList AguaLEnvPromoteCv AguaLPendingBlockRecord AguaLPendingIwPrefix.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRulePointers.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub X64Words.eqb ld64 bound set64 exec invoke run.
Local Ltac reduce_body H :=
  cbn [step evalC evalCmp evalE evalArgs evalBin bind setLocs setLoc setHeap
    locals localsInit nth Nat.eqb hd tl heap] in H.

Section Properties.
Variable Accept : word -> Prop.
Definition Span limit m src n := forall j, 0 <= j < U n ->
  U (add src (W j)) < limit /\ Accept (cell m (add src (W j))).
Definition Vector m src n := Span (top m) m src n.
Lemma move limit m t src n :
  Preserved limit m t -> Span limit m src n -> Span limit t src n.
Proof.
  intros [_ Same] Data j Index.
  destruct (Data j Index) as [Fits Valid]. rewrite Same by exact Fits. split;assumption.
Qed.
Lemma copied k limit dst src n m values t :
  run P k "iw_copy" [dst;src;n] m = Ok (values,t) ->
  Span limit m src n ->
  limit <= U dst -> U dst + U n <= top m -> top m < wordModulus ->
  top t = top m /\ Vector t dst n.
Proof.
  revert dst src n m values t.
  induction k as [|k IH]; intros dst src n m values t Run Data Start End Safe;
    destruct (@invoke_body _ _ _ _ _ _ _ _ AguaLPendingIwWrites.iw_loop
      (from_run _ _ _ _ _ _ Run)) as (sig & last & Body & _ & Final);
    [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaLPendingIwWrites.copyLoop body] in Body. reduce_body Body.
  destruct (X64Words.eqb n (W 0)) eqn:Empty; reduce_body Body.
  - injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap] in Final. subst t.
    apply X64Words.eqb_spec in Empty. subst n. split;[reflexivity|].
    intros j Bad. rewrite zero_unsigned in Bad. lia.
  - pose proof (AguaLPendingBasisWidth.pred _ Empty) as Dec.
    pose proof (U_range (sub n (W 1))) as Range.
    pose proof (Data 0 ltac:(lia)) as Head. rewrite add_zero in Head.
    destruct (ld64 m (tier0 200) src) as [v|err] eqn:Load; reduce_body Body; [|discriminate].
    destruct (bound dst (words m (tier0 200))) eqn:Write; reduce_body Body; [|discriminate].
    rewrite invoke_from_run in Body. cbn [heap setHeap] in Body.
    destruct (run P k "iw_copy"
      [add dst (W 1);add src (W 1);sub n (W 1)] (set64 m (tier0 200) dst v))
      as [[rs next]|err] eqn:Tail; reduce_body Body; [|discriminate].
    injection Body as Signal Last. subst last.
    apply (f_equal heap) in Final. cbn [heap setHeap setLoc] in Final. subst t.
    assert (Inc : U (add dst (W 1)) = U dst + 1) by (apply offset; lia).
    pose proof (store limit m dst v ltac:(lia) Start) as Written.
    assert (Suffix : Span limit m (add src (W 1)) (sub n (W 1))).
    { intros j Index. rewrite add_assoc,add_word_constants. apply Data. lia. }
    pose proof (move _ _ _ _ _ Written Suffix) as Still.
    destruct (IH _ _ _ _ _ _ Tail Still ltac:(lia)
      ltac:(rewrite write_top; lia) ltac:(rewrite write_top; exact Safe)) as [Top RowsTail].
    rewrite write_top in Top. split; [exact Top|].
    intros j Index. destruct (Z.eq_dec j 0) as [->|Pos].
    + rewrite add_zero. split;[lia|].
      rewrite (AguaLPendingBlockRecord.copy _ _ _ _ _ _ _ Tail ltac:(lia) dst ltac:(lia)).
      assert (Stored : cell (set64 m (tier0 200) dst v) dst = v)
        by (apply read_word_here; exact Write).
      pose proof (front_id_ld64 _ _ _ _ Load) as Read. change (cell m src = v) in Read.
      rewrite Stored,<- Read. exact (proj2 Head).
    + pose proof (RowsTail (j-1) ltac:(lia)) as Row.
      rewrite add_assoc,add_word_constants in Row. replace (1+(j-1)) with j in Row by lia.
      exact Row.
Qed.
Theorem cons k row ptr n m values t :
  run P k "sl_cons" [row;ptr;n] m = Ok (values,t) ->
  Accept row -> Vector m ptr n ->
  Vector t (hd (W 0) values) (hd (W 0) (tl values)).
Proof.
  intros Run Valid Data.
  destruct (@invoke_body _ _ _ _ _ _ _ _ sl_cons_code (from_run _ _ _ _ _ _ Run))
    as (sig & last & Body & Result & Final).
  destruct k as [|k]; [rewrite exec_zero in Body; discriminate|].
  rewrite exec_unroll in Body. cbn [AguaCheckerSourceFn1509 body] in Body. reduce_body Body.
  destruct (X64Words.eqb (add n (W 1)) (W 0)) eqn:Guard; reduce_body Body; [discriminate|].
  rewrite invoke_from_run in Body. cbn [heap] in Body.
  destruct (run P k "iw_alloc" [add n (W 1)] m)
    as [[base next]|err] eqn:Alloc; reduce_body Body; [|discriminate].
  destruct (bound (hd (W 0) base) (words next (tier0 200))) eqn:Write;
    reduce_body Body; [|discriminate].
  rewrite invoke_from_run in Body. cbn [heap setLoc setHeap] in Body.
  match type of Body with
  | context [run ?p ?fuel "iw_copy" ?args ?start] =>
      destruct (run p fuel "iw_copy" args start) as [[rs after]|err] eqn:Copy;
        reduce_body Body; [|discriminate]
  end.
  injection Body as Signal Last. subst sig last.
  apply (f_equal heap) in Final. cbn [heap setLoc] in Final. subst t.
  rewrite Result. cbn [retVal hd tl].
  pose proof (AguaLPendingEnvPush.no_wrap _ Guard) as Count.
  destruct (allocated _ _ _ _ _ Alloc) as (Grow & Base & Safe & Bump).
  pose proof (U_range n).
  assert (Inc : U (add (hd (W 0) base) (W 1)) = top m + 1).
  { rewrite offset by lia. lia. }
  pose proof (join _ _ _ _ Grow
    (store (top m) next (hd (W 0) base) row (proj1 Grow) ltac:(lia))) as Written.
  pose proof (move _ _ _ _ _ Written Data) as Still.
  destruct (copied _ _ _ _ _ _ _ _ Copy Still ltac:(lia)
    ltac:(rewrite write_top; lia) ltac:(rewrite write_top; lia)) as [Top More].
  rewrite write_top in Top.
  intros j Index. destruct (Z.eq_dec j 0) as [->|Pos].
  - rewrite add_zero. split;[lia|].
    rewrite (AguaLPendingBlockRecord.copy _ _ _ _ _ _ _ Copy ltac:(lia) (hd (W 0) base) ltac:(lia)).
    assert (Stored : cell (set64 next (tier0 200) (hd (W 0) base) row) (hd (W 0) base) = row)
      by (apply read_word_here; exact Write).
    rewrite Stored. exact Valid.
  - pose proof (More (j-1) ltac:(lia)) as Rest.
    rewrite add_assoc,add_word_constants in Rest. replace (1+(j-1)) with j in Rest by lia.
    exact Rest.
Qed.
End Properties.
End AguaLPendingRulePointers.
Print Assumptions ConLeche.AguaLPendingRulePointers.AguaLPendingRulePointers.move
  ConLeche.AguaLPendingRulePointers.AguaLPendingRulePointers.copied
  ConLeche.AguaLPendingRulePointers.AguaLPendingRulePointers.cons.
