(** All physical stamp fields are bounded throughout growth, independently
    of the probe keys and of any invariant on live values. The header is
    also a multiple of four. Residues separate other fields even if the
    supplied slot index wraps during address calculation. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoGeometry
  AguaLArenaMemoRecordGeometry AguaLArenaMemoMoveMemory AguaLArenaMemoRehashModel
  AguaLArenaMemoGrowModel AguaLArenaMemoFreshMemory AguaLArenaMemoPutNoGrow
  AguaLPendingLevelMemo AguaLPendingLqReset.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoGeometry
  AguaLArenaMemoRecordGeometry AguaLArenaMemoMoveMemory AguaLArenaMemoRehashModel
  AguaLArenaMemoGrowModel AguaLArenaMemoFreshMemory AguaLArenaMemoPutNoGrow
  AguaLPendingLevelMemo AguaLPendingLqReset.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingStampMemory.

Definition Keeps epoch m := memoStamp schema m = epoch /\ Bounded m.
Lemma header_one : U (W 1) mod 4 <> 0.
Proof. discriminate. Qed.
Lemma header_two : U (W 2) mod 4 <> 0.
Proof. discriminate. Qed.
Lemma header_zero : U (W 0) mod 4 = 0.
Proof. reflexivity. Qed.
Local Opaque U W add mul set64.

Lemma read m epoch address value i :
  (U address mod 4 = 0 -> value = epoch) -> U i mod 4 = 0 ->
  U (readWord m (tier0 105) i) <= U epoch ->
  U (readWord (set64 m (tier0 105) address value) (tier0 105) i) <= U epoch.
Proof.
  intros Correct Field Old. rewrite read_word_set64.
  destruct (tierEq (tier0 105) (tier0 105) && X64Words.eqb address i &&
    bound address (words m (tier0 105))) eqn:Hit; [|exact Old].
  apply andb_true_iff in Hit as [Same _].
  apply andb_true_iff in Same as [_ Same].
  apply X64Words.eqb_spec in Same. subst address.
  rewrite (Correct Field). apply Z.le_refl.
Qed.

Lemma write epoch m address value :
  (U address mod 4 = 0 -> value = epoch) ->
  Keeps epoch m -> Keeps epoch (set64 m (tier0 105) address value).
Proof.
  intros Correct [Stamp [Header Slots]].
  assert (Same : memoStamp schema (set64 m (tier0 105) address value) = memoStamp schema m).
  { unfold memoStamp. rewrite read_word_set64_other by discriminate. reflexivity. }
  split; [exact (eq_trans Same Stamp)|]. unfold Bounded. rewrite Same.
  subst epoch. split.
  - exact (read _ _ _ _ _ Correct header_zero Header).
  - intros j Small. unfold memoSlots,len64 in Small. rewrite size_set64 in Small.
    unfold memoSlotStamp.
    apply (read m (memoStamp schema m) address value (mul j (W 4)) Correct).
    + rewrite <- (add_zero (mul j (W 4))). exact (memo_field_residue j 0 ltac:(lia)).
    + exact (Slots j Small).
Qed.

Lemma field epoch m slot offset value :
  1 <= offset < 4 -> Keeps epoch m ->
  Keeps epoch (set64 m (tier0 105) (memoAddress slot offset) value).
Proof.
  intros Range Good. apply write; [|exact Good]. rewrite memo_field_residue by lia. intros Equal. exfalso. lia.
Qed.

Lemma count epoch m value :
  Keeps epoch m ->
  Keeps epoch (set64 m (tier0 1) (add (memoControl schema) (W 1)) value).
Proof.
  intros [Stamp Old].
  assert (Same : memoStamp schema (set64 m (tier0 1) (add (memoControl schema) (W 1)) value) =
                 memoStamp schema m).
  { unfold memoStamp. rewrite read_word_set64_index by apply memo_control_successor_distinct.
    reflexivity. }
  split; [exact (eq_trans Same Stamp)|].
  unfold Bounded. rewrite Same. split.
  - rewrite read_word_set64_other by discriminate. exact (proj1 Old).
  - intros j Small. unfold memoSlots,len64 in Small. rewrite size_set64 in Small.
    unfold memoSlotStamp. rewrite read_word_set64_other by discriminate.
    exact (proj2 Old j Small).
Qed.

Lemma move epoch m slot x y v :
  Keeps epoch m ->
  Keeps epoch (memoMoveMemory (memoArray schema) m slot epoch x y v).
Proof.
  intro Good. unfold memoMoveMemory.
  do 3 (apply field; [lia|]). apply write; [intros; reflexivity|exact Good].
Qed.

Lemma prefix epoch m slot x y n :
  Keeps epoch m -> Keeps epoch (memoFreshPrefix schema m slot epoch x y n).
Proof.
  intro Good. unfold memoFreshPrefix, memoFreshHead. apply count.
  do 2 (apply field; [lia|]). apply write; [intros; reflexivity|exact Good].
Qed.

Lemma install epoch m base amount n :
  Keeps epoch m -> Keeps epoch (memoGrowMemory schema m epoch base amount n).
Proof.
  intro Good. unfold memoGrowMemory. apply count.
  apply write; [intros E; contradiction (header_two E)|].
  apply write; [intros E; contradiction (header_one E)|].
  apply write; [intros; reflexivity|exact Good].
Qed.

Lemma rehash fuel epoch base amount cursor n m final live :
  Keeps epoch m ->
  memoRehashFuel fuel (memoArray schema) epoch base amount cursor n m =
    Some (final,live) ->
  Keeps epoch final.
Proof.
  revert cursor n m. induction fuel as [|fuel IH];
    intros cursor n m Good Run; cbn [memoRehashFuel] in Run.
  - injection Run as E F. subst final. exact Good.
  - destruct (U cursor <? U base); [|injection Run as E F; subst final; exact Good].
    destruct (memoRehashLive (memoArray schema) m epoch cursor).
    + cbn beta zeta in Run.
      destruct (memoSlotProbe (memoArray schema) m
        (memoRecordWord (memoArray schema) m cursor 1)
        (memoRecordWord (memoArray schema) m cursor 2) epoch base amount)
        as [|flag rest]; [discriminate|].
      destruct (X64Words.eqb flag (W 0)); [|discriminate].
      exact (IH _ _ _ (move _ _ _ _ _ _ Good) Run).
    + exact (IH _ _ _ Good Run).
Qed.

Theorem grow epoch base amount m final n :
  Keeps epoch m ->
  memoGrowAt schema epoch base amount m = Some (final,n) ->
  Keeps epoch final.
Proof.
  intros Good Run. unfold memoGrowAt in Run.
  destruct (X64Words.eqb (mul amount (W 2)) (W 0)); [discriminate|].
  destruct (U (evalBin BShr (len64 m (tier0 (memoArray schema))) (W 2)) <?
            U (add (add base amount) (mul amount (W 2)))); [discriminate|].
  destruct (memoRehash (memoArray schema) epoch (add base amount) (mul amount (W 2))
    base (W 0) m) as [[mid live]|] eqn:Moved; [|discriminate].
  injection Run as E F. subst final. apply install. unfold memoRehash in Moved.
  exact (rehash _ _ _ _ _ _ _ _ _ Good Moved).
Qed.
End AguaLPendingStampMemory.
Print Assumptions AguaLPendingStampMemory.write AguaLPendingStampMemory.prefix
  AguaLPendingStampMemory.rehash AguaLPendingStampMemory.grow.
