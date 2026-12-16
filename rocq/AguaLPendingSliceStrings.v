(** A successful bulk copy bounds the unescaped run. For an escape,
    derive the next count from the actual utf8_put invocation. The
    emitter works modulo 2^64, even for a cursor in the last tier. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLCapacityWords
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaHandleBitOps AguaLFrontPoolRoom
  AguaLFrontPoolAppendFrame AguaLFrontUtf8Code AguaLFrontUtf8Model
  AguaLFrontUtf8Execution AguaLFrontUtf8ReadResult AguaLFrontUtf8PoolCursor
  AguaLProtectedControlCell AguaLPendingSliceSingle AguaLPendingSliceCount
  AguaCheckerSourceData AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLCapacityWords
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaHandleBitOps AguaLFrontPoolRoom
  AguaLFrontPoolAppendFrame AguaLFrontUtf8Code AguaLFrontUtf8Model
  AguaLFrontUtf8Execution AguaLFrontUtf8ReadResult AguaLFrontUtf8PoolCursor
  AguaLProtectedControlCell AguaLPendingSliceSingle AguaLPendingSliceCount.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceStrings.
Local Notation P := AguaCheckerSourceProgram.

Definition bulk src classes :=
  Seq (Scan8 8 src (Var 4) (Var 1) classes)
  (Seq (Assign 11 (Binary BAdd (Var 10) (Var 3)))
  (Seq (Assign 12 (Binary BSub (Var 8) (Var 4)))
  (Seq (Ite (Compare Ult (Len64T 0 (Var 9)) (Var 11)) (Stop (Const (W 0))) Skip)
  (Seq (Ite (Compare Ult (Binary BSub (Len64T 0 (Var 9)) (Var 11)) (Var 12)) (Stop (Const (W 0))) Skip)
  (Seq (Copy8W (Tier 0 (Var 9)) (Var 11) src (Var 4) (Var 12))
  (Seq (Assign 3 (Binary BAdd (Var 3) (Var 12))) (Assign 4 (Var 8)))))))).
Definition emit := Call [3%nat] "utf8_put" [Var 2;Var 3;Var 7].
Definition iterate src classes esc :=
  Seq (bulk src classes)
    (Ite (Compare Ult (Var 4) (Var 1))
      (Seq (Call [6%nat;7%nat;8%nat] esc [Var 4;Var 1])
      (Seq (Ite (Compare Eq (Var 6) (Const (W 0))) (Stop (Const (W 0))) Skip)
      (Seq emit
      (Seq (Ite (Compare Ule (Var 8) (Var 4)) (Stop (Const (W 0))) Skip) (Assign 4 (Var 8)))))) Skip).
Definition quoted limit src classes esc :=
  Seq (Ite (Compare Ult (Var 1) (Var 0)) (Stop (Const (W 0))) Skip)
  (Seq (Ite (Compare Ult limit (Var 1)) (Stop (Const (W 0))) Skip)
  (setup 9 10 (Seq (Assign 4 (Var 0))
    (Seq (While (Compare Ult (Var 4) (Var 1)) (iterate src classes esc)) finish)))).

Lemma live : lookup P "str_put_esc" = Some (FunDecl 2 13
  (quoted (Len8 243) (ArrBytes 243) AguaCheckerSourceData0001 "esc_one")).
Proof. reflexivity. Qed.
Lemma rom : lookup P "pre_str_put_esc" = Some (FunDecl 2 13
  (quoted (Const (W 15700)) (RomBytes AguaCheckerSourceData0010) AguaCheckerSourceData0001 "pre_esc_one")).
Proof. reflexivity. Qed.
Lemma utf8 : lookup P "utf8_put" = Some exactUtf8Put.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram W U add sub exec invoke
  scanN copy8w utf8Words.
Lemma added m top count n :
  PoolSmall m -> PoolRoom m top count ->
  blockBound (add (poolIndex top) count) n (words m (tierA 0 (poolTier top))) = true ->
  PoolRoom m top (add count n).
Proof.
  intros Small Room Bound. unfold blockBound in Bound. apply Z.leb_le in Bound.
  pose proof (pool_room_small _ _ _ Small Room).
  pose proof (pool_small_selected _ (poolTier top) Small).
  pose proof (pool_index_bound top). pose proof (U_range count). pose proof (U_range n).
  rewrite add_unsigned,Z.mod_small in Bound by (unfold wordModulus;lia).
  unfold PoolRoom. rewrite add_unsigned,Z.mod_small by (unfold wordModulus;lia). lia.
Qed.

Lemma copied src classes : Keeps (Held 9 10) (bulk src classes).
Proof.
  intros k s t Start Run.
  apply (AguaLPendingSliceCount.advance k 9 10 (bulk src classes) s t eq_refl Start Run).
  intros Small Room. destruct Start as (_ & Tier & Index & _).
  cbn [bulk step evalE evalC evalWarr evalCmp evalBin bind setLoc setHeap locals heap Nat.eqb] in Run.
  destruct ((U (locals s 4) <=? U (locals s 1)) &&
    (U (locals s 1) <=? Z.of_nat (List.length (src8 (heap s) src)))) eqn:Scan;
    cbn [step evalE evalC evalWarr evalCmp evalBin bind setLoc setHeap locals heap Nat.eqb] in Run;
    [|discriminate Run].
  repeat match type of Run with
  | context [if ?test then _ else _] =>
      destruct test eqn:?;
      cbn [step evalE evalC evalWarr evalCmp evalBin bind setLoc setHeap locals heap Nat.eqb] in Run;
      try discriminate Run
  end.
  injection Run as End. subst t.
  match goal with
  | Bound : blockBound _ _ _ && blockBound _ _ _ = true |- _ =>
      apply andb_true_iff in Bound as [Fit _]; rewrite Tier,Index in Fit;
      exact (added _ _ _ _ Small Room Fit)
  end.
Qed.

(** The observed guard subtracts the whole tier base after adding
    the last byte offset. Cancel a possible wrap before comparing
    against the physical array length. *)
Lemma utf8_room m top count cp advanced final :
  PoolSmall m -> PoolRoom m top count ->
  utf8PutModel m top count cp = Some (advanced,final) ->
  PoolRoom m top advanced.
Proof.
  intros Small Room Run.
  pose proof (pool_room_small _ _ _ Small Room) as Sum.
  pose proof (pool_index_bound top). pose proof (U_range count).
  set (n := Z.of_nat (List.length (utf8Words cp))).
  assert (Len : 1 <= n <= 4) by (unfold n;pose proof (utf8_words_length cp);lia).
  unfold utf8PutModel in Run. cbv zeta in Run.
  change (evalBin BShr top (W 40)) with (poolTier top) in Run.
  change (evalBin BShl (poolTier top) (W 40)) with (utf8Base top) in Run.
  fold n in Run.
  destruct (U (len64 m (tierA 0 (poolTier top))) <=?
    U (sub (add (add top count) (W (n-1))) (utf8Base top))) eqn:Check; [discriminate|].
  injection Run as Count Memory. subst advanced.
  apply Z.leb_gt in Check.
  rewrite sub_unsigned,add_unsigned,Zminus_mod_idemp_l,(pool_slice_add_unsigned _ _ Sum),
    utf8_pool_base,(word_constant_value (n-1)) in Check by (unfold wordModulus;lia).
  rewrite Z.mod_small in Check by (unfold wordModulus;lia).
  unfold PoolRoom.
  rewrite add_unsigned,(word_constant_value n),Z.mod_small by (unfold wordModulus;lia).
  pose proof (observed_length_le (tierA 0 (poolTier top)) m). lia.
Qed.

Lemma emitted : Keeps (Held 9 10) emit.
Proof.
  intros k s t Start Run.
  apply (AguaLPendingSliceCount.advance k 9 10 emit s t eq_refl Start Run).
  intros Small Room. cbn [emit step evalArgs evalE bind] in Run.
  destruct (invoke P (exec P k) "utf8_put" [locals s 2;locals s 3;locals s 7] s)
    as [[vs u]|err] eqn:Call; cbn [bind] in Run; [|discriminate].
  destruct (utf8_put_invoke _ _ _ _ _ _ _ _ _ utf8 Call) as [_ [advanced [Values Model]]].
  subst vs. injection Run as Eq. subst t. exact (utf8_room _ _ _ _ _ _ Small Room Model).
Qed.

Lemma kept src classes esc : helpers esc = true -> Keeps (Held 9 10) (iterate src classes esc).
Proof.
  intro Good. unfold iterate. apply sequence; [apply copied|].
  apply branch; [|apply unchanged;reflexivity].
  apply sequence.
  { apply unchanged. unfold fixed,aside. cbn [controlSafeb]. rewrite Good. reflexivity. }
  apply sequence; [apply unchanged;reflexivity|].
  apply sequence; [exact emitted|apply unchanged;reflexivity].
Qed.

Theorem strings limit src classes esc k s :
  helpers esc = true -> locals s 3 = W 0 -> Track k (quoted limit src classes esc) s.
Proof.
  intros Good Zero. unfold quoted.
  split; [apply quiet;reflexivity|]. intros a First. rewrite (stopped _ _ _ _ _ First).
  split; [apply quiet;reflexivity|]. intros b Second. rewrite (stopped _ _ _ _ _ Second).
  apply start; [right;split;reflexivity|exact Zero|].
  intros t Held0. apply (past _ 9 10); [reflexivity|reflexivity| |exact Held0].
  intros u Held1. apply (through _ 9 10); [reflexivity| | |exact Held1].
  - apply loop; [reflexivity|exact (kept _ _ _ Good)].
  - intros w Held2. exact (AguaLPendingSliceCount.publish _ 9 10 w Held2).
Qed.
End AguaLPendingSliceStrings.
Print Assumptions AguaLPendingSliceStrings.copied AguaLPendingSliceStrings.utf8_room
  AguaLPendingSliceStrings.emitted AguaLPendingSliceStrings.strings.
