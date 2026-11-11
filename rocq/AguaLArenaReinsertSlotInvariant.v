(** Each concrete keep/move/swap placement preserves the admissible slot
    classification. A displaced marked entry moves to the current range slot. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel
  AguaLArenaGrowSweepModel AguaLArenaGrowthValues AguaLArenaGrowthGeometry AguaLArenaReinsertInvariant
  AguaLArenaReinsertPlaceModel AguaLArenaReinsertObservations.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowSweepModel AguaLArenaGrowthValues
  AguaLArenaGrowthGeometry AguaLArenaReinsertInvariant AguaLArenaReinsertPlaceModel AguaLArenaReinsertObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertSlotInvariant.
Local Opaque U W add mul sub.
Theorem reinsert_slots_preserved a ob n upper bt c KP later i j v q m : RawLayout a ob n m ->
  U i<U n -> U j<U n -> U i<U upper -> U bt<halfModulus ->
  LiveU bt v -> U v<=U bt+U c -> KP (sub (sub v bt) (W 1)) q -> q=sweepKey a ob i m ->
  (forall k,U k<U n -> RawSlotOK a ob upper bt c KP later m i k) ->
  forall k,U k<U n -> RawSlotOK a ob upper bt c KP later (fst (reinsertPlacement a ob i j v q m)) i k.
Proof.
  intros Layout I J Range Base Live Count Key Q Slots k K; unfold RawSlotOK.
  rewrite (reinsert_values a ob n i j k v q m Layout I J K),
    (reinsert_keys a ob n i j k v q m Layout I J K).
  destruct (eqb j i) eqn:Same.
  - destruct (eqb i k) eqn:Here.
    + apply eqb_spec in Here; subst k; rewrite <-Q; right; left; exact (conj Live (conj Count Key)).
    + exact (Slots k K).
  - destruct (halfModulus<=?U (upRead m a ob j)) eqn:Marked.
    + apply Z.leb_le in Marked.
      destruct (reins_marked_slot a ob upper bt c KP later m i j Base (Slots j J) Marked)
        as [OldLive [OldBound [OldKey OldRange]]].
      destruct (eqb i k) eqn:Here.
      * apply eqb_spec in Here; subst k; right; right.
        exact (conj Marked (conj OldLive (conj OldBound (conj OldKey (or_introl (conj (Z.le_refl _) Range)))))).
      * destruct (eqb j k) eqn:There; [right; left; exact (conj Live (conj Count Key))|exact (Slots k K)].
    + destruct (eqb i k) eqn:Here.
      * left; rewrite zero_unsigned; exact (proj1 (U_range bt)).
      * destruct (eqb j k) eqn:There; [right; left; exact (conj Live (conj Count Key))|exact (Slots k K)].
Qed.
Print Assumptions reinsert_slots_preserved.
End AguaLArenaReinsertSlotInvariant.
