(** At the end of reinsertion the marked-range invariant yields the full
    original lookup/slot relation, including every intervening live probe slot. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaGrowthValues AguaLArenaReinsertInvariant.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaGrowthValues AguaLArenaReinsertInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthFinished.
Definition RawSlotsOK a ob n bt c KP hs m :=
  (forall j,U j<U n -> U (slotDecode (upRead m a ob j) bt)<=U c) /\
  (forall j,U j<U n -> slotDecode (upRead m a ob j) bt<>W 0 ->
    KP (sub (slotDecode (upRead m a ob j) bt) (W 1)) (sweepKey a ob j m)) /\
  forall x,U x<U c -> exists d,
    slotDecode (upRead m a ob (walk n (home (hs x) n) d)) bt=add x (W 1) /\
    forall e,(e<d)%nat -> slotDecode (upRead m a ob (walk n (home (hs x) n) e)) bt<>W 0.
Local Opaque U W add sub.
Theorem live_decode_value bt v : U bt<U v -> U (slotDecode v bt)=U v-U bt.
Proof.
  intro Live; unfold slotDecode; rewrite (proj2 (Z.leb_gt _ _) Live),sub_unsigned,Z.mod_small;
    pose proof (U_range v); pose proof (U_range bt); lia.
Qed.
Theorem live_decode_nonzero bt v : U bt<U v -> slotDecode v bt<>W 0.
Proof. intros Live Zero; apply (f_equal U) in Zero; rewrite live_decode_value,zero_unsigned in Zero by exact Live; lia. Qed.
Lemma finished_slot a ob n upper bt c KP hs m0 m i j : U bt<halfModulus -> U upper<=U i ->
  ReinsInv a ob n upper bt c KP hs (fun _=>False) m0 m i -> U j<U n ->
  U (upRead m a ob j)<=U bt \/
  (LiveU bt (upRead m a ob j) /\ U (upRead m a ob j)<=U bt+U c /\
    KP (sub (sub (upRead m a ob j) bt) (W 1)) (sweepKey a ob j m)).
Proof.
  intros Base End Inv J.
  pose proof (reins_no_marked a ob n upper bt c KP hs m0 m i Base End Inv j J) as NoMark.
  destruct (reins_slots a ob n upper bt c KP hs (fun _=>False) m0 m i Inv j J) as [Free|[Live|[Marked Rest]]]; auto; lia.
Qed.
Theorem reins_finished a ob n upper bt c KP hs m0 m i : U bt+U c+1<halfModulus -> U upper<=U i ->
  ReinsInv a ob n upper bt c KP hs (fun _=>False) m0 m i -> RawSlotsOK a ob n bt c KP hs m.
Proof.
  intros Bound End Inv; assert (Base:U bt<halfModulus) by (pose proof (U_range c); lia).
  split.
  - intros j J; destruct (finished_slot a ob n upper bt c KP hs m0 m i j Base End Inv J)
      as [Free|[[Live Unmarked] [Count Key]]].
    + unfold slotDecode; rewrite (proj2 (Z.leb_le _ _) Free),zero_unsigned; exact (proj1 (U_range c)).
    + rewrite live_decode_value by exact Live; lia.
  - split.
    + intros j J Nonzero; destruct (finished_slot a ob n upper bt c KP hs m0 m i j Base End Inv J)
        as [Free|[[Live Unmarked] [Count Key]]].
      * unfold slotDecode in Nonzero; rewrite (proj2 (Z.leb_le _ _) Free) in Nonzero; contradiction.
      * unfold slotDecode; rewrite (proj2 (Z.leb_gt _ _) Live); exact Key.
    + intros x X; destruct (reins_all_found a ob n upper bt c KP hs m0 m i Bound End Inv x X)
        as [d [At Path]]; exists d; split.
      * rewrite At; apply node_word_decode with c; assumption.
      * intros e E; apply live_decode_nonzero; exact (proj1 (Path e E)).
Qed.
Theorem raw_slots_original schema hash KP m tier c count :
  U c=Z.of_nat count ->
  RawSlotsOK (tierA (slotArray schema) tier) (slotStart (slotArray schema) m tier)
    (slotCount (slotArray schema) m tier) (slotBase m tier) c (KP m tier) (hash m tier) m ->
  SlotsOK schema hash KP m tier count.
Proof.
  intros Count [Bound [Key Found]]; unfold SlotsOK; split.
  - intros j J; rewrite <-Count; exact (Bound j J).
  - split.
    + intros j J Nonzero; exact (Key j J Nonzero).
    + intros x X; rewrite <-Count in X; exact (Found x X).
Qed.
Print Assumptions reins_finished.
End AguaLArenaGrowthFinished.
