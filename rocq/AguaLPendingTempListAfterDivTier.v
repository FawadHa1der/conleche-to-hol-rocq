(** The first argument of each division worker is shifted into a
    designated store-tier local before its loop. The syntax check
    identifies that local for every actual store in the loop. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLArenaPool AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceCopies AguaLPendingTempListAfterTagged
  AguaLPendingTempListAfterDivFlow AguaLPendingTempListAfterDivEntry
  AguaCheckerSourcePart013 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLArenaPool AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceCopies AguaLPendingTempListAfterTagged.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterDivTier.
Local Notation P := AguaCheckerSourceProgram.
Local Notation worker := AguaLPendingTempListAfterDivFlow.worker.
Definition Starts c := exists j tail, c = Seq (shift 0 j) tail /\
  tagged j tail = true /\ unwritten j tail = true.
Local Ltac identify fn parameter H :=
  change (Some fn = Some parameter) in H;injection H as Eq;subst parameter;
  unfold Starts,shift;do 2 eexists;split;[reflexivity|split;reflexivity].
Lemma header f fd : worker f = true -> lookup P f = Some fd -> Starts (body fd).
Proof.
  unfold AguaLPendingTempListAfterDivFlow.worker. intros Pick Find.
  apply existsb_exists in Pick as [name [Names Same]]. apply String.eqb_eq in Same. subst f.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction.
  - identify AguaCheckerSourceFn0425 fd Find.
  - identify AguaCheckerSourceFn0438 fd Find.
  - identify AguaCheckerSourceFn0440 fd Find.
Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U exec invoke poolTier.
Lemma start k c s : Starts c -> poolTier (locals s 0) = W 1 -> Scope k c s.
Proof.
  intros (j & tail & -> & Uses & No) High. split;[exact I|].
  intros mid Shift. cbn [shift step evalE bind] in Shift. injection Shift as Eq. subst mid.
  apply (guarded _ j). split;[exact Uses|]. split;[exact No|].
  change (locals (setLoc s j (poolTier (locals s 0))) j = W 1).
  cbn [locals setLoc]. rewrite Nat.eqb_refl. exact High.
Qed.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma reach owner k c s : At owner k c s -> worker owner = true -> Scope k c s.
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
  - apply (start _ _ _ (header _ _ Pick Lookup)).
    exact (AguaLPendingTempListAfterDivEntry.input_tier input pins _ _ _ _ _ _ _ Parent Pick Args).
Qed.
Theorem tier owner k a e i value s u :
  At owner k (St64T a e i value) s -> worker owner = true ->
  evalE e s = Ok u -> u = W 1.
Proof. intros Path Pick Read. exact (reach _ _ _ _ Path Pick u Read). Qed.
End Actual.
End AguaLPendingTempListAfterDivTier.
Print Assumptions AguaLPendingTempListAfterDivTier.header
  AguaLPendingTempListAfterDivTier.tier.
