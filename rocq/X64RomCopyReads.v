(** Compute the two live source addresses and their common loop bound
    from the pin-array descriptor. The intermediate heap is covered too. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CompilerBin
  X64CheckAPinStart X64PinReads X64PresizeReads X64RomParentSteps
  X64RomScanSource X64RomArenaSource X64RomCopyPrepSource X64RomCopyStore
  AguaL AguaLAbiInitialHeap AguaLBceState AguaLTable AguaLTableFacts
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLCheckLoadedNanonPush
  AguaCheckerTable AguaCheckerInlinedData.
Import X64Words X64 X64Memory X64MemoryFrames X64CompilerBin
  X64CheckAPinStart X64PinReads X64PresizeReads X64RomParentSteps
  X64RomScanSource X64RomArenaSource X64RomCopyPrepSource X64RomCopyStore
  AguaLAbiInitialHeap AguaLBceState AguaLTable AguaLTableFacts
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLCheckLoadedNanonPush.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomCopyReads.
Local Opaque load X64.store nanonPushed checkerTable AguaCheckerInlinedData0001.

Definition srcAt G i := offset (pinBase G) i.
Definition copyLimit G := srcAt G 12.

Lemma plus_two G : add (srcAt G 10) (W 2) = copyLimit G.
Proof. exact (offset_add (pinBase G) 10 2). Qed.
Lemma plus_one G i : add (srcAt G i) (W 1) = srcAt G (i+1).
Proof. exact (offset_add (pinBase G) i 1). Qed.
Lemma plus_word G j : add (StoreAddress G j) (W 8) = StoreAddress G (j+1).
Proof.
  change (offset (offset (headerBase G 0) (8*j)) 8 =
          offset (headerBase G 0) (8*(j+1))).
  rewrite offset_add. f_equal. lia.
Qed.

Lemma source_window G m bytes :
  layoutTable G = checkerTable -> LayoutOk G -> MemRel G m bytes ->
  (12 <= List.length (AguaL.bytes m pinsArray))%nat ->
  U (srcAt G 10) < U (copyLimit G) /\ U (srcAt G 11) < U (copyLimit G).
Proof.
  intros Table Layout M Room.
  pose proof (proj1 pins_location) as Dom. rewrite <- Table in Dom.
  pose proof (@layout_byte_end G _ Layout (@table_pos8_bounds _ _ Dom)) as Bound.
  rewrite (mem_size8 M _ Dom) in Room.
  unfold copyLimit, srcAt, pinBase. rewrite !address_offset.
  rewrite !address_value by (rewrite Nat2Z.inj_add; lia).
  split; lia.
Qed.

Local Lemma byte_frame m a i v n :
  AguaL.bytes (AguaL.set64 m a i v) n = AguaL.bytes m n.
Proof. reflexivity. Qed.
Lemma copied_pins input pins : AguaL.bytes (copiedE input pins) pinsArray =
  AguaL.bytes (nanonPushed input pins) pinsArray.
Proof. unfold copiedE. rewrite byte_frame. reflexivity. Qed.

Local Lemma pure_cells pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  nth_error pins 10 = Some (B 69) /\ nth_error pins 11 = Some (B 113).
Proof.
  intro Prefix. destruct scan_pin_prefix as [rest First].
  rewrite Prefix, First. split; reflexivity.
Qed.
Local Lemma select_cell (xs ys : list byte) i x :
  xs = ys -> nth_error ys i = Some x -> nth_error xs i = Some x.
Proof. intros Eq Read. now rewrite Eq. Qed.

Lemma pin_cells input pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  nth_error (AguaL.bytes (nanonPushed input pins) pinsArray) 10 = Some (B 69) /\
  nth_error (AguaL.bytes (copiedE input pins) pinsArray) 11 = Some (B 113).
Proof.
  intro Prefix.
  destruct (pure_cells pins extra Prefix) as [E q].
  split.
  - exact (select_cell _ _ 10 _ (pushed_bytes input pins) E).
  - exact (select_cell _ _ 11 _ (eq_trans (copied_pins input pins)
      (pushed_bytes input pins)) q).
Qed.

Lemma pin_cell G m bytes j ch :
  layoutTable G = checkerTable -> MemRel G m bytes ->
  nth_error (AguaL.bytes m pinsArray) j = Some ch ->
  load 1 bytes (srcAt G j) = Some (UB ch).
Proof.
  intros Table M Read.
  pose proof (proj1 pins_location) as Dom. rewrite <- Table in Dom.
  unfold srcAt, pinBase. rewrite address_offset. apply load_single.
  exact (mem_get8 M pinsArray Dom j Read).
Qed.

Lemma copy_room input pins :
  Z.of_nat 0 < Z.of_nat (List.length (AguaL.words (nanonPushed input pins) (AguaL.tier0 0))) /\
  Z.of_nat 1 < Z.of_nat (List.length (AguaL.words (copiedE input pins) (AguaL.tier0 0))).
Proof.
  unfold copiedE. rewrite size_set64, arena_words. split; reflexivity.
Qed.

Lemma copy_values bytes G :
  let m := put (put bytes G 0 (W 69)) G 1 (W 113) in
  load 8 m (StoreAddress G 0) = Some (U (W 69)) /\
  load 8 m (StoreAddress G 1) = Some (U (W 113)).
Proof.
  intro m. unfold m, put, StoreAddress. split.
  - rewrite (@store_preserves_other_array_word _ _ 1 0 (W 113)) by (unfold wordModulus; lia).
    apply load_store_word.
  - apply load_store_word.
Qed.
End X64RomCopyReads.
