(** The checker requires an owned caller window and a zero region.
    Supply exactly those via blank in the background of install.
    No checker bytes or input bytes are written at checker entry. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64SetupStoreBytes
  X64ELFMapping X64ELFMainCall X64ELFRelocations X64OutputSteps X64OutputFrame
  X64MainMapRoute X64MainLoop X64MainReadBytes X64MainGrowWitness
  X64MainJointFrame X64MainStreamFrame X64MainRegionFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLBufferCall.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64SetupStoreBytes
  X64ELFMapping X64ELFMainCall X64ELFRelocations X64OutputSteps X64OutputFrame
  X64MainMapRoute X64MainLoop X64MainReadBytes X64MainGrowWitness
  X64MainJointFrame X64MainStreamFrame X64MainRegionFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLBufferCall.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainEntryMemory.

Definition allocBase b input := Z.to_nat (placed b input).
Definition allocSize := Z.to_nat regionSize.
Definition inputAddr b := Z.to_nat (2642696+b).

Definition Reserve b sp input :=
  StackRoom b sp /\ 2642696+b + 2 * amount input <= Z.of_nat sp /\
  placed b input + regionSize + 24 <= Z.of_nat sp.

Definition background b sp input old :=
  blank (allocBase b input) allocSize sp old.

Definition origin f b value sp input old :=
  install f b value (background b sp input old).

Definition preparedMemory f b value sp mode input old :=
  seed (seed (origin f b value sp input old) sp (W 0)) (sp+40)%nat mode.

Definition preparedData f b value sp mode path desc input d :=
  setMem (setReg (setReg (setReg d RSP (address (sp+8))) R12 path) RBP desc)
    (preparedMemory f b value sp mode input (dmem d)).

Lemma alloc_base b input : 0 <= b -> Z.of_nat (allocBase b input) = placed b input.
Proof.
  intro Low. unfold allocBase. apply Z2Nat.id.
  pose proof (amount_nonneg input). pose proof (placed_bounds b input). unfold regionSize in *. lia.
Qed.

Lemma alloc_aligned b input :
  0 <= b -> Z.of_nat (allocBase b input) mod 4096 = 0.
Proof. intro Low. rewrite (alloc_base _ _ Low). apply placed_page. Qed.

Lemma alloc_size : Z.of_nat allocSize = regionSize.
Proof. unfold allocSize. apply Z2Nat.id. unfold regionSize. lia. Qed.

Lemma input_addr b : 0 <= b -> Z.of_nat (inputAddr b) = 2642696+b.
Proof. intro Low. unfold inputAddr. apply Z2Nat.id. lia. Qed.

Local Opaque W U load store install blank allocSize allocBase inputAddr.

Lemma input_word b : 0 <= b -> address (inputAddr b) = arena b.
Proof. intro Low. unfold address. rewrite (input_addr _ Low). reflexivity. Qed.

Lemma base_word b input : 0 <= b -> address (allocBase b input) = W (placed b input).
Proof. intro Low. unfold address. rewrite (alloc_base _ _ Low). reflexivity. Qed.

Lemma size_word : address allocSize = W regionSize.
Proof. unfold address. rewrite alloc_size. reflexivity. Qed.

Lemma prepared_below f b value sp mode input old x :
  StackRoom b sp -> (x < sp)%nat ->
  preparedMemory f b value sp mode input old (address x) =
  origin f b value sp input old (address x).
Proof.
  intros (_ & _ & Top) Below. unfold preparedMemory,seed.
  repeat rewrite (local_frame sp) by lia. reflexivity.
Qed.

Lemma origin_image f text b value sp input old :
  CheckerFile f text -> StackRoom b sp ->
  ImageAt f b (origin f b value sp input old).
Proof.
  intros Binary (Low & Above & Top) a p Range. unfold origin.
  rewrite (installed _ _ _ _ _ _ Binary), site_value by (unfold Offsets in Range; lia).
  replace (a+b-b) with a by lia. rewrite relocate_outside.
  - destruct Range as [[Ro ->]|[Ex ->]].
    + apply read_only_mapping. lia.
    + apply executable_mapping. lia.
  - intros slot Member. pose proof (checker_relocations slot Member). unfold Offsets in Range. lia.
Qed.

Theorem prepared_fallback f text b value sp mode path desc input d :
  CheckerFile f text -> StackRoom b sp ->
  Fallback f b sp mode path desc (preparedMemory f b value sp mode input (dmem d))
    (preparedData f b value sp mode path desc input d).
Proof.
  intros Binary Stack.
  pose proof (origin_image f text b value sp input (dmem d) Binary Stack) as Image.
  destruct Stack as (Low & Above & Top).
  set (s := preparedData f b value sp mode path desc input d).
  set (m := origin f b value sp input (dmem d)).
  assert (Pos : regs s RSP = address (sp+8)) by reflexivity.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Pos|].
  split; [exact (seed_read (seed m sp (W 0)) (sp+40)%nat mode)|].
  split; [reflexivity|]. split.
  - change (ImageAt f b (seed (seed m sp (W 0)) (sp+40)%nat mode)). unfold seed.
    apply keep_store; [exact Low|lia|lia|].
    apply keep_store; [exact Low|lia|lia|exact Image].
  - exists (U (W 0)). rewrite (stack_slot sp s Pos).
    change (load 8 (seed (seed m sp (W 0)) (sp+40)%nat mode) (address sp) = Some (U (W 0))).
    rewrite (seed_local sp (sp+40)%nat sp (seed m sp (W 0)) mode Top ltac:(lia) ltac:(lia) ltac:(lia)).
    exact (seed_read _ _ _).
Qed.

Definition Tracks f b value sp input old entry :=
  forall x, OutsideInput b sp input x ->
    dmem entry (address x) = origin f b value sp input old (address x).

Lemma tracked_zero f text b value sp input old entry x :
  CheckerFile f text -> Reserve b sp input -> Tracks f b value sp input old entry ->
  (allocBase b input <= x < allocBase b input + allocSize \/ sp-24 <= x < sp)%nat ->
  dmem entry (address x) = Some (B 0).
Proof.
  intros Binary [(Low & Above & Top) [_ Space]] Frame Range.
  pose proof (alloc_base b input Low). pose proof alloc_size. pose proof (amount_nonneg input).
  pose proof (placed_bounds b input).
  assert (Fit : Z.of_nat x < wordModulus) by (unfold regionSize in *; lia).
  unfold Tracks in Frame. rewrite Frame by (unfold OutsideInput, regionSize in *; lia).
  unfold origin,background. rewrite (installed_outside _ _ _ _ _ _ Binary).
  - apply blank_byte; [exact Fit|lia].
  - right. rewrite address_value by exact Fit. unfold regionSize in *. lia.
Qed.

Lemma tracked_slice f b value sp input old entry a xs :
  StackRoom b sp -> Tracks f b value sp input old entry ->
  0 <= a -> a + Z.of_nat (List.length xs) <= 2642696 ->
  BytesAt (origin f b value sp input old) (W (a+b)) xs ->
  BytesAt (dmem entry) (W (a+b)) xs.
Proof.
  intros (Low & Above & Top) Frame Start EndAt Read i v Cell.
  assert (Bound : (i < List.length xs)%nat).
  { apply nth_error_Some. rewrite Cell. discriminate. }
  set (x := Z.to_nat (a+b+Z.of_nat i)).
  assert (Pos : Z.of_nat x = a+b+Z.of_nat i) by (unfold x; rewrite Z2Nat.id by lia; reflexivity).
  assert (Addr : offset (W (a+b)) i = address x).
  { unfold offset, address. rewrite U_W, Z.mod_small by lia. rewrite Pos. reflexivity. }
  specialize (Read i v Cell). rewrite Addr in Read |- *.
  unfold Tracks in Frame. rewrite Frame by (unfold OutsideInput; lia). exact Read.
Qed.

End X64MainEntryMemory.
