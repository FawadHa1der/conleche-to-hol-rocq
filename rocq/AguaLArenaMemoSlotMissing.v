(** The actual finite probe cannot report a free slot before a logical memo
    binding: every such binding has a live path from the same home slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoProbe AguaLArenaMemoProbeMiss AguaLArenaMemoRehashModel.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoProbe AguaLArenaMemoProbeMiss AguaLArenaMemoRehashModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoSlotMissing.
Theorem memo_slot_missing K V schema codec VR epoch base count m f k1 k2 slot steps :
  MemoAt K V schema codec VR epoch base count m f -> validKey K codec k1 k2 ->
  memoSlotProbe (memoArray schema) m k1 k2 epoch base count=[W 0;slot;steps] -> f (decodeKey K codec k1 k2)=None.
Proof.
  intros [_ [_ Complete]] Valid Miss.
  unfold memoSlotProbe in Miss.
  destruct (memo_probe_miss_path (words m (tier0 (memoArray schema))) k1 k2 epoch
    base count (memoHome k1 k2 count) (W 0) slot steps Miss)
    as [distance [Slot [Free Path]]].
  unfold memoProbeWord in Free,Path;rewrite add_zero in Free.
  change (memoSlotStamp schema m (memoRun base count k1 k2 distance)<>epoch) in Free.
  assert (PathModel:forall earlier,(earlier<distance)%nat ->
    memoSlotStamp schema m (memoRun base count k1 k2 earlier)=epoch /\
    ~(memoKey1 schema m (memoRun base count k1 k2 earlier)=k1 /\
      memoKey2 schema m (memoRun base count k1 k2 earlier)=k2)).
  { intros earlier Before;specialize (Path earlier Before);rewrite add_zero in Path;exact Path. }
  clear Path;rename PathModel into Path.
  destruct (f (decodeKey K codec k1 k2)) as [value|] eqn:Found;[|reflexivity].
  destruct (Complete (decodeKey K codec k1 k2) value Found) as [_ [_ [position [Live [Key1 [Key2 Earlier]]]]]].
  rewrite (codec_roundtrip K codec k1 k2 Valid) in Live,Key1,Key2,Earlier;cbn [fst snd] in Live,Key1,Key2,Earlier.
  exfalso;destruct (Nat.lt_ge_cases position distance) as [Before|After].
  - exact (proj2 (Path position Before) (conj Key1 Key2)).
  - destruct (Nat.eq_dec position distance) as [Equal|Different].
    + subst position;exact (Free Live).
    + exact (Free (Earlier distance ltac:(lia))).
Qed.
Print Assumptions memo_slot_missing.
End AguaLArenaMemoSlotMissing.
