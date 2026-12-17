(** At every low-tier publication the base is the actual current
    cursor. Scratch-only arithmetic and promotion cannot cause a
    low-tier publication, even on a partial execution. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLArenaPool AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceDirect AguaLPendingSliceWrites AguaLPendingSliceScratch
  AguaLPendingSliceFrontier AguaLPendingTempListAfterHigh AguaLPendingTempListAfterPiHigh
  AguaLPendingTempListAfterFrontierCode AguaCheckerSourcePart029 AguaCheckerSourcePart033
  AguaCheckerSourcePart045 AguaCheckerSourcePart048 AguaCheckerSourcePart055
  AguaCheckerSourcePart056 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLArenaPool AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingTempListAfterFrontierCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterFrontierBase.
Local Notation P := AguaCheckerSourceProgram.
Definition low_writer owner := existsb (String.eqb owner)
  ["ls_put";"nat_dec";"pre_ls_put";"pre_nat_dec";"pre_str_put_esc";
   "rom_lit";"rom_put";"stk_pool";"str_put_esc"].
Lemma cases owner : AguaLPendingSliceWrites.writer owner = true ->
  low_writer owner = true \/ owner = "pls_arm" \/ AguaLPendingSliceScratch.outside owner = false.
Proof.
  unfold AguaLPendingSliceWrites.writer. intro Pick. apply existsb_exists in Pick as [f [Names Same]].
  apply String.eqb_eq in Same. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction;
    first [left;reflexivity|right;left;reflexivity|right;right;reflexivity].
Qed.
Lemma start k j tail s : verified j tail = true ->
  Scope k (Seq (AguaLPendingSliceDirect.load j) tail) s.
Proof.
  intro Yes. split;[exact I|]. intros t Run. apply (scoped _ _ _ _ Yes).
  rewrite (AguaLPendingSliceDirect.loaded _ _ _ _ Run).
  unfold Saved. cbn [setLoc locals heap]. rewrite Nat.eqb_refl. reflexivity.
Qed.
Local Ltac identify fn target H :=
  change (Some fn = Some target) in H;injection H as Eq;subst target.
Local Ltac skip_prefix := split;[apply silent;reflexivity|];intros ? _.
Lemma entry owner fd k s : low_writer owner = true -> lookup P owner = Some fd ->
  Scope k (body fd) s.
Proof.
  unfold low_writer. intros Pick Find. apply existsb_exists in Pick as [f [Names Same]].
  apply String.eqb_eq in Same. subst owner.
  cbn [List.In] in Names. repeat destruct Names as [<-|Names];try contradiction.
  - identify AguaCheckerSourceFn0959 fd Find. cbn [body AguaCheckerSourceFn0959].
    apply (start _ 2%nat);reflexivity.
  - identify AguaCheckerSourceFn1062 fd Find. cbn [body AguaCheckerSourceFn1062].
    apply (start _ 2%nat);reflexivity.
  - identify AguaCheckerSourceFn1771 fd Find. cbn [body AguaCheckerSourceFn1771].
    apply (start _ 2%nat);reflexivity.
  - identify AguaCheckerSourceFn1775 fd Find. cbn [body AguaCheckerSourceFn1775].
    apply (start _ 2%nat);reflexivity.
  - identify AguaCheckerSourceFn1811 fd Find. cbn [body AguaCheckerSourceFn1811].
    do 2 skip_prefix. apply (start _ 2%nat);reflexivity.
  - identify AguaCheckerSourceFn1454 fd Find. cbn [body AguaCheckerSourceFn1454].
    apply (start _ 1%nat);reflexivity.
  - identify AguaCheckerSourceFn1460 fd Find. cbn [body AguaCheckerSourceFn1460].
    do 4 skip_prefix. apply (start _ 2%nat);reflexivity.
  - identify AguaCheckerSourceFn1538 fd Find. cbn [body AguaCheckerSourceFn1538].
    apply (start _ 2%nat);reflexivity.
  - identify AguaCheckerSourceFn1551 fd Find. cbn [body AguaCheckerSourceFn1551].
    do 2 skip_prefix. apply (start _ 2%nat);reflexivity.
Qed.
Local Opaque AguaCheckerSourceProgram abiFuelM W U.
Section Actual.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Lemma reached owner k c s : At owner k c s -> low_writer owner = true -> Scope k c s.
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
  - destruct (IH Pick) as [Clean|(j & Code & _ & Start)].
    + exact (silent _ _ _ Clean).
    + exact (scoped _ _ _ _ Code Start).
  - destruct (IH Pick) as [Clean|(j & Code & Keep & Start)].
    + left. exact Clean.
    + right. exists j. exact (conj Code (conj Keep (keeps _ _ Keep _ _ _ Start Prefix))).
  - exact (entry _ _ _ _ Pick Lookup).
Qed.
Theorem low owner k b d s x :
  AguaLPendingSliceWrites.writer owner = true ->
  At owner (Datatypes.S k) (St64 1 (Const (W 0)) (Binary BAdd b d)) s ->
  evalE b s = Ok x -> poolTier (poolTop (heap s)) = W 0 -> x = poolTop (heap s).
Proof.
  intros Pick Path Eval Tag. destruct (cases _ Pick) as [Cold|[Arm|Hot]].
  - exact (reached _ _ _ _ Path Cold b d x eq_refl Eval).
  - subst owner. pose proof (AguaLPendingTempListAfterPiHigh.high input pins _ _ _ _ _ Path) as High.
    exact (False_rect _ (AguaLPendingSliceFrontier.apart (eq_trans (eq_sym Tag) High))).
  - pose proof (AguaLPendingTempListAfterHigh.high input pins _ _ _ _ Path Hot) as High.
    exact (False_rect _ (AguaLPendingSliceFrontier.apart (eq_trans (eq_sym Tag) High))).
Qed.
End Actual.
End AguaLPendingTempListAfterFrontierBase.
Print Assumptions AguaLPendingTempListAfterFrontierBase.entry
  AguaLPendingTempListAfterFrontierBase.low.
