(** Width at allocated EREC addresses. An individual write of a narrow
    word preserves every previous width, including in the aliasing case.
    A later extension of the initialized prefix preserves this property
    for every vector actually inside the earlier prefix. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLPendingBasisWidth AguaLPendingTempHandles AguaLPendingTempSubPath
  AguaLEnvRecReadback AguaLEnvPromoteKeep AguaLErecStoredFields.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLArenaWriteRecordValue AguaLArenaPoolReadback AguaLFrontIdGet
  AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleStartFill.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque W U add sub set64 bound X64Words.eqb.
Definition Filled m d n := forall j, 0 <= j < U n ->
  Low (readWord m (tier0 136) (add d (W j))).
Definition Preserve m t := forall a,
  Low (readWord m (tier0 136) a) -> Low (readWord t (tier0 136) a).
Lemma frame m t : words t (tier0 136) = words m (tier0 136) -> Preserve m t.
Proof. intros Same a. unfold readWord. now rewrite Same. Qed.
Lemma chain m t z : Preserve m t -> Preserve t z -> Preserve m z.
Proof. intros First Next a Small. exact (Next a (First a Small)). Qed.
Lemma empty m n d : X64Words.eqb n (W 0) = true -> Preserve m m /\ Filled m d n.
Proof.
  intro Test. split; [intros a Small; exact Small|].
  apply X64Words.eqb_spec in Test. subst n. intros j Index. rewrite zero_unsigned in Index. lia.
Qed.
Lemma prepend m t d n x :
  X64Words.eqb n (W 0) = false ->
  bound d (words m (tier0 136)) = true -> Low x ->
  Preserve (set64 m (tier0 136) d x) t ->
  Filled t (add d (W 1)) (sub n (W 1)) ->
  Preserve m t /\ Filled t d n.
Proof.
  intros More Slot Small Later Tail. split.
  - intros a Before. apply Later. rewrite read_word_set64.
    match goal with
    | |- Low (if ?b then _ else _) => destruct b; [exact Small|exact Before]
    end.
  - intros j Index. pose proof (AguaLPendingBasisWidth.pred _ More) as Pred.
    destruct (Z.eq_dec j 0) as [->|Pos].
    + rewrite add_zero. apply Later. now rewrite read_word_here by exact Slot.
    + pose proof (Tail (j-1) ltac:(lia)) as Narrow.
      rewrite add_assoc,add_word_constants in Narrow.
      replace (1 + (j-1)) with j in Narrow by lia. exact Narrow.
Qed.
Lemma env m d n : Filled m d n -> AguaLPendingTempSubPath.Env m d n.
Proof.
  intros All j v Index Load. rewrite <- (front_id_ld64 _ _ _ _ Load). exact (All _ Index).
Qed.
Definition Same m t d n := forall j, 0 <= j < U n ->
  readWord t (tier0 136) (add d (W j)) = readWord m (tier0 136) (add d (W j)).
Lemma later m t d n : Same m t d n -> Filled m d n -> Filled t d n.
Proof. intros Keep All j Index. rewrite (Keep _ Index). exact (All _ Index). Qed.
Local Notation pool := AguaLEnvRecReadback.active.
Lemma prefix m t d n :
  U d + U n <= Z.of_nat (List.length (pool m)) ->
  AguaLEnvPromoteKeep.Keep (pool m) t -> Same m t d n.
Proof.
  intros Inside [_ Ext] j Index.
  pose proof (U_range d). pose proof (U_range n).
  assert (Bound : Z.of_nat (List.length (pool m)) < wordModulus).
  { unfold pool. rewrite firstn_length.
    pose proof (U_range (readWord m (tier0 1) (W 129))). lia. }
  pose proof (AguaLErecStoredFields.address d (U n) j Index ltac:(lia)) as Address.
  pose proof (AguaLEnvPromoteKeep.ext_length _ _ Ext) as Len.
  assert (Cell : forall z, (List.length (pool m) <= List.length (pool z))%nat ->
    nth_error (pool z) (Z.to_nat (U (add d (W j)))) =
    Some (readWord z (tier0 136) (add d (W j)))).
  { intros z More. apply AguaLEnvRecReadback.present.
    all: unfold pool in More; rewrite !firstn_length in More;
      unfold pool in Inside; rewrite firstn_length in Inside;
      pose proof (U_range (readWord z (tier0 1) (W 129))); lia. }
  pose proof (Ext _ _ (Cell m (Nat.le_refl _))) as Read.
  rewrite (Cell t Len) in Read. now injection Read.
Qed.
End AguaLPendingRuleStartFill.
