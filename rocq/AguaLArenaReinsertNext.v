(** The actual displaced value agrees with the updated source slot exactly
    when marked; an unmarked continuation means that source slot is finished. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowthValues
  AguaLArenaGrowthGeometry AguaLArenaReinsertPlaceModel AguaLArenaReinsertObservations.
Import X64Words AguaL AguaLArenaSlots AguaLArenaGrowUpModel AguaLArenaGrowthValues
  AguaLArenaGrowthGeometry AguaLArenaReinsertPlaceModel AguaLArenaReinsertObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertNext.
Definition SourceValue a ob i m v :=
  (halfModulus<=U v -> v=upRead m a ob i) /\ (U v<halfModulus -> U (upRead m a ob i)<halfModulus).
Local Opaque U W add mul sub.
Theorem source_value_initial a ob i m : SourceValue a ob i m (upRead m a ob i).
Proof. split; trivial. Qed.
Theorem reinsert_next a ob n i j v q m : RawLayout a ob n m -> U i<U n -> U j<U n -> U v<halfModulus ->
  SourceValue a ob i (fst (reinsertPlacement a ob i j v q m)) (snd (reinsertPlacement a ob i j v q m)).
Proof.
  intros Layout I J Small; unfold SourceValue.
  rewrite (reinsert_values a ob n i j i v q m Layout I J I),eqb_refl.
  unfold reinsertPlacement; destruct (eqb j i); cbn [snd].
  - rewrite zero_unsigned; split; [unfold halfModulus; lia|intros; exact Small].
  - destruct (halfModulus<=?U (upRead m a ob j)) eqn:Marked; cbn [snd].
    + apply Z.leb_le in Marked; split; [reflexivity|lia].
    + rewrite zero_unsigned; split; unfold halfModulus; lia.
Qed.
Print Assumptions reinsert_next.
End AguaLArenaReinsertNext.
