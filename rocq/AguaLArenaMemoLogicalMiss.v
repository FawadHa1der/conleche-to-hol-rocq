(** The actual finite probe cannot report a free slot before a logical memo
    binding: every such binding has a live path from the same home slot. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoProbe AguaLArenaMemoProbeMiss AguaLArenaMemoFindFunction.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaMemoRelation
  AguaLArenaMemoProbe AguaLArenaMemoProbeMiss AguaLArenaMemoFindFunction.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoLogicalMiss.
Theorem memo_model_miss K V schema codec VR m f k1 k2 slot steps :
  MemoRelation K V schema codec VR m f -> validKey K codec k1 k2 ->
  memoFindModel schema m k1 k2=[W 0;slot;steps] -> f (decodeKey K codec k1 k2)=None.
Proof.
  intros [_ [_ [_ [_ [_ Complete]]]]] Valid Miss.
  unfold memoFindModel in Miss.
  destruct (memo_probe_miss_path (words m (tier0 (memoArray schema))) k1 k2 (memoStamp schema m)
    (memoBase schema m) (memoCount schema m) (memoHome k1 k2 (memoCount schema m)) (W 0) slot steps Miss)
    as [distance [Slot [Free Path]]].
  unfold memoProbeWord in Free,Path;rewrite add_zero in Free.
  change (memoSlotStamp schema m (memoRun (memoBase schema m) (memoCount schema m) k1 k2 distance)<>memoStamp schema m) in Free.
  assert (PathModel:forall earlier,(earlier<distance)%nat ->
    memoSlotStamp schema m (memoRun (memoBase schema m) (memoCount schema m) k1 k2 earlier)=memoStamp schema m /\
    ~(memoKey1 schema m (memoRun (memoBase schema m) (memoCount schema m) k1 k2 earlier)=k1 /\
      memoKey2 schema m (memoRun (memoBase schema m) (memoCount schema m) k1 k2 earlier)=k2)).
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
Print Assumptions memo_model_miss.
End AguaLArenaMemoLogicalMiss.
