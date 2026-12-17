(** Only the selected live recursor rules need a level vector.
    A decoded level slice in the active EREC prefix supplies the
    bound. Adapted from AguaLPendingParamVectors for LevelKind. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaMemory
  AguaLEnvRec AguaLEnvRecReadback AguaLErecStoredFields AguaLPendingNameFrame
  AguaLPendingNameFields AguaLPendingNameHeaders AguaLPendingTempRuleLookup
  AguaLPendingTempSubPath.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaMemory
  AguaLEnvRec AguaLPendingNameFrame AguaLPendingNameFields.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempRuleRows.
Local Notation pool := AguaLEnvRecReadback.active.
Local Opaque W U add mul decode encode ld64.

Definition Recursor m p := Row m p /\ ld64 m (tier0 136) p = Ok (W 5).
Definition Rule m q := exists p rules count j,
  Recursor m p /\
  ld64 m (tier0 136) (add p (W 7)) = Ok rules /\
  ld64 m (tier0 136) (add p (W 8)) = Ok count /\
  U j < U count /\ q = AguaLPendingTempRuleLookup.addr rules j.
Definition Slice m q base count := exists mode,
  Rule m q /\ ld64 m (tier0 136) (add q (W 3)) = Ok mode /\ mode <> W 0 /\
  ld64 m (tier0 136) (add q (W 4)) = Ok base /\
  ld64 m (tier0 136) (add q (W 5)) = Ok count /\ count <> W 0.
Definition Decoded m := forall q base count,
  Slice m q base count -> exists xs,
  hslice LevelKind (pool m) (Z.to_nat (U base)) (Z.to_nat (U count)) = Some xs.
Definition Table m := forall q base count, Slice m q base count -> AguaLPendingTempSubPath.Env m base count.
Lemma cell m start js levels :
  readHandles LevelKind (pool m) start js = Some levels ->
  forall i, In i js -> exists h,
    handleAt LevelKind (pool m) (start + i) = Some h.
Proof.
  revert levels. induction js as [|j rest IH];intros levels Slice0 i Place;[contradiction|].
  cbn [readHandles] in Slice0.
  destruct (handleAt LevelKind (pool m) (start+j)) as [h|] eqn:H0;[|discriminate].
  destruct (readHandles LevelKind (pool m) start rest) as [xs|] eqn:Tail;[|discriminate].
  destruct Place as [<-|Inside].
  - exists h. exact H0.
  - exact (IH xs ltac:(first [exact Tail|reflexivity]) i Inside).
Qed.
Theorem decoded m : Decoded m -> Table m.
Proof.
  intros All q base count Selection j n Index Load.
  destruct (All _ _ _ Selection) as [levels Vector].
  destruct (cell m _ _ _ Vector (Z.to_nat j) ltac:(apply in_seq;lia))
    as [h Place].
  destruct (proj1 (handleAt_spec _ _ _ _) Place) as (w & At & Small & _).
  assert (Bound : (Z.to_nat (U base) + Z.to_nat j < List.length (pool m))%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  unfold pool in Bound. rewrite firstn_length in Bound.
  pose proof (U_range base). pose proof (U_range (readWord m (tier0 1) (W 129))).
  assert (Offset : (Z.to_nat (U base) + Z.to_nat j)%nat = Z.to_nat (U (add base (W j)))).
  { rewrite (AguaLErecStoredFields.address base (j+1)) by lia. lia. }
  rewrite Offset in At. pose proof (AguaLPendingNameHeaders.loaded _ _ _ _ At Load) as Eq. subst n. exact Small.
Qed.
Lemma back m t q : Frame m t -> Rule t q -> Rule m q.
Proof.
  intros Keep (p & rules & count & j & [Ptr Tag] & Base & Count & Bound & At).
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Tag.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Base.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Count.
  exists p,rules,count,j. split;[|exact (conj Base (conj Count (conj Bound At)))].
  exact (conj (row_transfer _ _ _ Keep Ptr) Tag).
Qed.
Theorem transfer m t : Frame m t -> Table m -> Table t.
Proof.
  intros Keep All q base count (mode & Pointer & Mode & Live & Base & Count & Many)
    j n Inside Read.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Mode.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Base.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Count.
  rewrite (load _ _ 136 _ Keep (or_introl eq_refl)) in Read.
  refine (All q base count _ j n Inside Read).
  exists mode. exact (conj (back _ _ _ Keep Pointer)
    (conj Mode (conj Live (conj Base (conj Count Many))))).
Qed.
End AguaLPendingTempRuleRows.
Print Assumptions AguaLPendingTempRuleRows.decoded AguaLPendingTempRuleRows.transfer.
