(** name_rec_i emits the decimal digits under the tier returned
    by pool_room. The preceding dec_len call leaves the cursor alone. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaMemory AguaLArenaPool AguaLProtectedControlCell
  AguaLPendingLqPath AguaLPendingSliceHandoff AguaLPendingSliceTrace AguaLPendingSlicePoolTier
  AguaLPendingTempListAfterTagged AguaLPendingTempListAfterReserve AguaLPendingTempListAfterHigh
  AguaLPendingPinReadLevel AguaCheckerSourceProgram AguaCheckerSourcePart032.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaMemory AguaLArenaPool AguaLProtectedControlCell
  AguaLPendingLqPath AguaLPendingSliceHandoff AguaLPendingSliceTrace AguaLPendingTempListAfterTagged.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterName.
Local Notation P := AguaCheckerSourceProgram.
Local Notation tag := AguaLPendingSlicePoolTier.tag.
Lemma code : lookup P "name_rec_i" = Some AguaCheckerSourceFn1050.
Proof. reflexivity. Qed.
Lemma decimal : ControlClosed (W 0) (String.eqb "dec_len") P.
Proof. apply control_program_closed. vm_compute. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add abiFuelM invoke exec.
Lemma entry k s : tag s = W 1 -> Scope k (body AguaCheckerSourceFn1050) s.
Proof.
  intro Before. cbn [body AguaCheckerSourceFn1050].
  split;[exact I|]. intros a Count.
  assert (Top : poolTop (heap a) = poolTop (heap s)).
  { rewrite <- exec_unroll in Count.
    exact (exec_control_preserved _ _ _ _ decimal (Call [2%nat] "dec_len" [Var 1]) s Normal a eq_refl Count). }
  split;[exact I|]. intros b Run.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & mid & Args & Call & End).
  cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst args b.
  destruct (AguaLPendingTempListAfterReserve.room _ _ _ _ _ Call) as [Values _]. subst replies.
  split;[exact I|]. intros c Shift. cbn [step evalE bind] in Shift.
  injection Shift as Eq. subst c. apply (guarded _ 8%nat).
  split;[reflexivity|]. split;[reflexivity|].
  change (poolTier (poolTop (heap a)) = W 1). rewrite Top. exact Before.
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Theorem reached owner k c s :
  At owner k c s -> owner = "name_rec_i" -> Scope k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup];intro Pick.
  - discriminate Pick.
  - exact (proj1 (IH Pick)).
  - exact (proj2 (IH Pick) mid Prefix).
  - destruct b;[exact (proj1 (IH Pick))|exact (proj2 (IH Pick))].
  - destruct (IH Pick) as [j Fixed]. exact (guarded _ _ _ _ Fixed).
  - destruct (IH Pick) as [j Fixed]. exists j.
    exact (conj (proj1 Fixed) (conj (proj1 (proj2 Fixed)) (keep _ _ _ _ _ Fixed Prefix))).
  - subst name. pose proof (@Descend _ _ _ _ _ _ _ _ _ _ _ _ Parent Args Lookup) as Start.
    rewrite code in Lookup. injection Lookup as Eq. subst fd. apply entry.
    exact (AguaLPendingTempListAfterHigh.high input pins _ _ _ _ Start eq_refl).
Qed.
Theorem tier k a e i value s u :
  At "name_rec_i" k (St64T a e i value) s ->
  evalE e s = Ok u -> u = W 1.
Proof. intros Path Read. exact (reached _ _ _ _ Path eq_refl u Read). Qed.
End Actual.
End AguaLPendingTempListAfterName.
Print Assumptions AguaLPendingTempListAfterName.decimal
  AguaLPendingTempListAfterName.entry
  AguaLPendingTempListAfterName.tier.
