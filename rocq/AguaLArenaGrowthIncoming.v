(** Recover the pre-sweep live-slot and node-presence facts from the
    original lookup invariant, rather than assuming an intermediate table. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowSweepModel
  AguaLArenaGrowthValues AguaLArenaGrowthFinished AguaLArenaSweepStepInvariant.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaGrowthValues
  AguaLArenaGrowthFinished AguaLArenaSweepStepInvariant.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowthIncoming.
Local Opaque U W add sub.
Theorem raw_slots_old a ob n bt c KP hs m : U bt+U c+1<halfModulus ->
  RawSlotsOK a ob n bt c KP hs m -> OldSlots a ob n bt c KP m.
Proof.
  intros Bound [Counts [Keys Found]] j J; destruct (U (upRead m a ob j)<=?U bt) eqn:Free.
  - left; apply Z.leb_le; exact Free.
  - apply Z.leb_gt in Free; right.
    pose proof (Counts j J) as Count; rewrite live_decode_value in Count by exact Free.
    split; [unfold LiveU; lia|]; split; [lia|].
    pose proof (Keys j J (live_decode_nonzero bt (upRead m a ob j) Free)) as Key.
    unfold slotDecode in Key; rewrite (proj2 (Z.leb_gt _ _) Free) in Key; exact Key.
Qed.
Theorem decode_node_word bt c v x : U bt+U c+1<halfModulus -> U x<U c ->
  slotDecode v bt=add x (W 1) -> v=nodeWord bt x.
Proof.
  intros Bound X Decode; pose proof (U_range bt) as B; pose proof (U_range c) as C; pose proof (U_range x) as XR.
  assert (Value:U (add x (W 1))=U x+1).
  { rewrite add_unsigned,one_unsigned,Z.mod_small; unfold wordModulus,halfModulus in *; lia. }
  assert (Live:U bt<U v).
  { unfold slotDecode in Decode; destruct (U v<=?U bt) eqn:Free.
    - apply (f_equal U) in Decode; rewrite zero_unsigned,Value in Decode; lia.
    - apply Z.leb_gt; exact Free. }
  apply (f_equal U) in Decode; rewrite live_decode_value,Value in Decode by exact Live.
  apply U_injective; rewrite (node_word_value bt c x Bound X); lia.
Qed.
Theorem raw_slots_nodes a ob n bt c KP hs m : U bt+U c+1<halfModulus -> 0<U n ->
  RawSlotsOK a ob n bt c KP hs m ->
  forall x,U x<U c -> exists j,U j<U n /\ upRead m a ob j=nodeWord bt x.
Proof.
  intros Bound Positive [Counts [Keys Found]] x X; destruct (Found x X) as [d [At Path]].
  exists (walk n (home (hs x) n) d); split.
  - apply walk_bounded,home_bounded; exact Positive.
  - apply decode_node_word with c; assumption.
Qed.
Print Assumptions raw_slots_nodes.
End AguaLArenaGrowthIncoming.
