(** Hoist specialization of the checked sparse memo proof. Payloads
    range over complete machine words, as required for source positions. *)
(** Successful actual memo growth preserves the complete sparse ID table
    and gives the exact installed doubled-region coordinates. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowthFrame
  AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoRehashModel AguaLArenaMemoGrowBounds
  AguaLArenaMemoMoveFrame AguaLArenaMemoGrowModel AguaLArenaMemoGrowLayout
  AguaLHoistMemoRelation AguaLHoistMemoRehashed AguaLHoistMemoGrowInstall.
Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaGrowthFrame
  AguaLArenaMemoLayout AguaLArenaMemoRelation AguaLArenaMemoRehashModel AguaLArenaMemoGrowBounds
  AguaLArenaMemoMoveFrame AguaLArenaMemoGrowModel AguaLArenaMemoGrowLayout
  AguaLHoistMemoRelation AguaLHoistMemoRehashed AguaLHoistMemoGrowInstall.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistMemoGrowth.
Local Opaque U W add mul eqb evalBin memoRehash memoGrowMemory.
Theorem hoist_memo_growth schema old table final moved : memoArray schema<>1%nat ->
  HoistSparseRelation schema old table ->
  memoGrowAt schema (memoStamp schema old) (memoBase schema old) (memoCount schema old) old=Some(final,moved) ->
  HoistSparseRelation schema final table /\ memoStamp schema final=memoStamp schema old /\
  memoBase schema final=add (memoBase schema old) (memoCount schema old) /\
  memoCount schema final=mul (memoCount schema old) (W 2).
Proof.
  intros Ctl Relation Run;pose proof Relation as [Room [Epoch [Region At]]].
  unfold memoGrowAt in Run;destruct (eqb (mul (memoCount schema old) (W 2)) (W 0)) eqn:Nonzero;[discriminate|].
  destruct (U (evalBin BShr (len64 old (tier0 (memoArray schema))) (W 2)) <?
    U (add (add (memoBase schema old) (memoCount schema old)) (mul (memoCount schema old) (W 2)))) eqn:Capacity;[discriminate|].
  destruct (memoRehash (memoArray schema) (memoStamp schema old) (add (memoBase schema old) (memoCount schema old))
    (mul (memoCount schema old) (W 2)) (memoBase schema old) (W 0) old) as [[middle live]|] eqn:Rehash;[|discriminate].
  injection Run as Memory Count;subst final moved.
  destruct (memo_grow_bounds schema old Region Nonzero Capacity) as [Base [Count Range]].
  assert (Positive:0<U (memoCount schema old)) by (pose proof (proj1 (proj2 Range));rewrite Count in H;lia).
  destruct (hoist_memo_rehashed schema old table (add (memoBase schema old) (memoCount schema old))
    (mul (memoCount schema old) (W 2)) middle live Relation Positive Base Range Rehash)
    as [Frame [Outside [Stamps NewAt]]].
  split.
  - apply (hoist_memo_grow_install schema old table _ _ middle live Ctl Relation Base Range Frame Outside Stamps NewAt).
  - assert (Stamp:memoStamp schema middle=memoStamp schema old).
    { unfold memoStamp,readWord;rewrite (growth_words _ _ _ Frame) by
        (intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence);reflexivity. }
    pose proof (memo_range_frame _ _ _ _ _ Frame Range) as CurrentRange.
    destruct (memo_grow_layout schema middle _ _ live Ctl CurrentRange) as [E [B [C S]]].
    rewrite Stamp in E,B,C;auto.
Qed.
Print Assumptions hoist_memo_growth.
End AguaLHoistMemoGrowth.
