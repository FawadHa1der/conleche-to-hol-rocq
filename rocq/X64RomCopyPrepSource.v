(** Resolve the generated Copy8W and calculate the two source writes.
    At the pointer-ready PC these writes are still pending on x64. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLAbiInitialHeap
  AguaLCheckLoadedNanonPush AguaLCheckLoadedPins AguaCheckerInlinedData
  X64RomParentSteps X64RomScanSource X64RomArenaSource.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap
  AguaLCheckLoadedNanonPush X64RomParentSteps X64RomScanSource X64RomArenaSource.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomCopyPrepSource.

Definition copyCommand := Copy8W (Tier 0 (Var 10)) (Var 11)
  (ArrBytes pinsArray) (Var 6) (Var 7).
Definition afterCopy :=
  match arenaTail with Seq _ (Seq _ tail) => tail | _ => Skip end.
Lemma generated_copy_shape : arenaTail = Seq Skip (Seq copyCommand afterCopy).
Proof. reflexivity. Qed.

Definition copiedE input pins :=
  set64 (nanonPushed input pins) (tier0 0) (W 0) (W 69).
Definition copiedEq input pins := set64 (copiedE input pins) (tier0 0) (W 1) (W 113).
Local Opaque arenaTail afterCopy nanonPushed AguaCheckerInlinedData0001.

Lemma copy_bounds input pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  blockBound (W 0) (W 2) (words (nanonPushed input pins) (tier0 0)) = true /\
  blockBound (W 10) (W 2) pins = true.
Proof.
  intro Prefix. unfold blockBound. rewrite arena_words. split; [reflexivity|].
  apply Z.leb_le. rewrite Prefix, List.length_app, Nat2Z.inj_add,
    AguaLCheckLoadedPins.pin_rom_size.
  change (U (W 10)) with 10. change (U (W 2)) with 2. lia.
Qed.

Lemma two_copy_bytes input pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  copy8w (nanonPushed input pins) (tier0 0) (W 0) pins (W 10) 2 = copiedEq input pins.
Proof.
  intro Prefix.
  assert (Reads : getD (B 0) pins 10 = B 69 /\ getD (B 0) pins 11 = B 113).
  { destruct scan_pin_prefix as [rest First]. rewrite Prefix, First. split; reflexivity. }
  destruct Reads as [E q]. cbn [copy8w].
  change (U (W 10)) with 10. change (U (add (W 10) (W 1))) with 11.
  rewrite E, q. reflexivity.
Qed.

Definition CopySource input pins :=
  forall p k (loc : nat -> word), loc 6%nat = W 10 -> loc 7%nat = W 2 ->
    loc 10%nat = W 0 -> loc 11%nat = W 0 ->
    step p k arenaTail (State (nanonPushed input pins) loc) =
    step p k afterCopy (State (copiedEq input pins) loc).

Theorem generated_copy input pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra -> CopySource input pins.
Proof.
  intros Prefix p k loc Start Count TierZero Pos.
  destruct (copy_bounds input pins extra Prefix) as [Dst Src].
  rewrite generated_copy_shape. unfold copyCommand.
  cbn [step evalWarr evalE bind heap locals src8].
  rewrite TierZero, Pos, Start, Count, pushed_bytes.
  change (tierA 0 (W 0)) with (tier0 0).
  rewrite Dst, Src. change (Z.to_nat (U (W 2))) with 2%nat.
  rewrite (two_copy_bytes input pins extra Prefix). reflexivity.
Qed.

End X64RomCopyPrepSource.
