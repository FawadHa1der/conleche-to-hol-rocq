(** The destination of pool_copy0 begins at alloc0Q, even when CTL[1]
    is being saved by a caller. Protect only old live slices. No premise
    about the source address, copied bytes, allocated endpoint, or result
    of the inner pool_alloc0 execution is needed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState
  AguaLArenaMemory AguaLArenaHandleBitOps AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppendFrames AguaLArenaSlots AguaLArenaWriteRecord
  AguaLArenaStoreReadFrame AguaLArenaNamePoolBytes AguaLArenaPool AguaLArenaPoolReadback
  AguaLArenaPoolPrefix AguaLArenaPoolGrow0 AguaLArenaPoolAlloc0
  AguaLArenaPoolCopy0Loop AguaLArenaPoolCopy0Memory AguaLArenaPoolCopy0
  AguaCheckerSourceProgram AguaCheckerSourcePart041 AguaLFrontStrPutPool.
Import ListNotations X64Words AguaL AguaLBceState
  AguaLArenaMemory AguaLArenaHandleBitOps AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaAppendFrames AguaLArenaSlots AguaLArenaWriteRecord
  AguaLArenaStoreReadFrame AguaLArenaNamePoolBytes AguaLArenaPool AguaLArenaPoolReadback
  AguaLArenaPoolPrefix AguaLArenaPoolGrow0 AguaLArenaPoolAlloc0
  AguaLArenaPoolCopy0Loop AguaLArenaPoolCopy0Memory AguaLArenaPoolCopy0.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPromoteCopy.
Local Notation P := AguaCheckerSourceProgram.

Lemma copy_code : lookup P "pool_copy0" = Some AguaCheckerSourceFn1314.
Proof. reflexivity. Qed.
Lemma alloc_code : lookup P "pool_alloc0" = Some AguaCheckerSourceFn1312.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add set64 poolTier poolIndex.

Definition SafeSlice m o n :=
  U n = 0 \/ U o + U n <= U (alloc0Q m) \/
  (1099511627776 <= U o /\ U o + U n <= 2199023255552).
Definition SafeRows c first second m := forall u i,
  U u < 2 -> U i < U (count (constructorSchema c) m u) ->
  SafeSlice m (field (constructorSchema c) m u i (W first))
    (field (constructorSchema c) m u i (W second)).
Definition LiveRows m := SafeRows CStr 1 2 m /\
  SafeRows CLit 1 2 m /\ SafeRows CLevels 0 1 m.
Definition Needed m := PoolSmall m /\ LiveRows m.

(** The usual live-slice predicate implies this footprint test. *)
Lemma from_live m o n : PoolOK m -> PoolSliceLive m o n -> SafeSlice m o n.
Proof.
  intros OK [Below [Low|[High|Saved]]]; right.
  - left. unfold alloc0Q,alloc0Low. rewrite (pool_tier_low _ Low),X64Words.eqb_refl.
    exact Below.
  - right. pose proof (AguaLFrontStrPutPool.pool_ok_top _ OK). lia.
  - left. unfold alloc0Q. destruct (alloc0Low (poolTop m)); assumption.
Qed.

Record Protected m t : Prop := {
  arrays : forall a, a <> tier0 0 -> a <> tier0 62 -> a <> tier0 1 -> words t a = words m a;
  controls : forall i, i <> W 0 -> readWord t (tier0 1) i = readWord m (tier0 1) i;
  size : List.length (words t (tier0 1)) = List.length (words m (tier0 1));
  capacity : U (alloc0Q m) < 1099511627776;
  earlier : forall i, Z.of_nat i < U (alloc0Q m) ->
    nth_error (words t (tier0 0)) i = nth_error (words m (tier0 0)) i
}.

Lemma header m n a : a <> tier0 62 -> a <> tier0 1 ->
  words (alloc0Mem m n) a = words m a.
Proof.
  intros Saved Control. unfold alloc0Mem,alloc0Header.
  destruct (alloc0Low (poolTop m)); apply words_set64_other; assumption.
Qed.

Theorem copied k s o n vs t :
  PoolSmall (heap s) ->
  invoke P (exec P k) "pool_copy0" [o;n] s = Ok (vs,t) ->
  Protected (heap s) (heap t).
Proof.
  intros Small Call.
  destruct (pool_copy0_literal_success _ _ _ _ _ _ _ copy_code alloc_code Call)
    as (_ & Facts & _ & Done).
  destruct (pool_alloc0_geometry _ _ _ _ Small Facts) as (Limit & _ & Cap & _).
  rewrite Done. constructor.
  - intros a Pool Saved Control. rewrite cp0W_other by exact Pool. apply header; assumption.
  - intros i Other. unfold readWord. rewrite cp0W_other by discriminate.
    change (readWord (alloc0Mem (heap s) n) (tier0 1) i = readWord (heap s) (tier0 1) i).
    unfold alloc0Mem,alloc0Header. destruct (alloc0Low (poolTop (heap s))).
    + apply read_word_set64_index. congruence.
    + apply read_word_set64_other. discriminate.
  - rewrite cp0W_size. unfold alloc0Mem. apply size_set64.
  - exact Cap.
  - intros i Before. rewrite cp0W_old_prefix.
    + rewrite header by discriminate. reflexivity.
    + rewrite header by discriminate. exact Limit.
    + rewrite header by discriminate. exact (proj1 Small).
    + exact Before.
Qed.

Theorem stores c m t : Protected m t -> StoreReadFrame (constructorSchema c) m t.
Proof.
  intro F. constructor.
  - exact (size _ _ F).
  - apply (controls _ _ F). intro Bad. apply (f_equal U) in Bad. rewrite !U_W in Bad. discriminate.
  - apply (controls _ _ F). intro Bad. apply (f_equal U) in Bad. rewrite !U_W in Bad. discriminate.
  - intros u Small. unfold count. apply (controls _ _ F).
    intro E. apply (f_equal U) in E.
    rewrite (count_address_value _ _ (constructor_schema_wf c) Small),zero_unsigned in E.
    pose proof (count_bounds _ (constructor_schema_wf c)). pose proof (U_range u). lia.
  - intro u. split; apply (arrays _ _ F);
      intro E; apply (f_equal arr) in E; destruct c; discriminate.
Qed.

Lemma field_copy c m t u i f : Protected m t ->
  field (constructorSchema c) t u i f = field (constructorSchema c) m u i f.
Proof. intro F. exact (read_framed_field _ _ _ _ _ _ (stores c _ _ F)). Qed.

Lemma point m t o n k : Protected m t -> SafeSlice m o n ->
  (k < Z.to_nat (U n))%nat ->
  poolRead t (add o (W (Z.of_nat k))) = poolRead m (add o (W (Z.of_nat k))).
Proof.
  intros F Safe Inside.
  assert (K : 0 <= Z.of_nat k < U n) by (pose proof (U_range n); lia).
  assert (Word : U (W (Z.of_nat k)) = Z.of_nat k).
  { apply word_constant_value. pose proof (U_range n). lia. }
  pose proof (capacity _ _ F) as Cap.
  assert (Address : U (add o (W (Z.of_nat k))) = U o + Z.of_nat k).
  { rewrite add_unsigned,Word. apply Z.mod_small.
    pose proof (U_range o). unfold SafeSlice in Safe. unfold wordModulus. lia. }
  destruct Safe as [Empty|[Low|High]]; [lia| |].
  - rewrite !pool_read_low by (rewrite Address; lia).
    rewrite !read_word_nat. unfold readAt.
    rewrite (earlier _ _ F (Z.to_nat (U (add o (W (Z.of_nat k)))))).
    + reflexivity.
    + rewrite Address. pose proof (U_range o). lia.
  - unfold poolRead. rewrite (pool_tier_high (add o (W (Z.of_nat k))) ltac:(rewrite Address; lia)).
    change (readWord t (Tiered 0 true) (poolIndex (add o (W (Z.of_nat k)))) =
      readWord m (Tiered 0 true) (poolIndex (add o (W (Z.of_nat k))))).
    unfold readWord.
    rewrite (arrays _ _ F (Tiered 0 true)) by discriminate. reflexivity.
Qed.

Theorem words_safe m t o n : Protected m t -> SafeSlice m o n ->
  poolWords t o n = poolWords m o n.
Proof.
  intros F Safe. unfold poolWords. change (W 0) with (W (Z.of_nat 0)).
  rewrite !pool_words_sequence. apply map_ext_in. intros k InList.
  apply in_seq in InList. apply (point _ _ _ _ _ F Safe). lia.
Qed.

Theorem bytes_safe m t o n : Protected m t -> SafeSlice m o n ->
  namePoolBytes t o n = namePoolBytes m o n.
Proof.
  intros F Safe. rewrite !name_pool_bytes_words,(words_safe _ _ _ _ F Safe). reflexivity.
Qed.
End AguaLPendingPromoteCopy.
