(** Recover the literal entry, dispatch and early phase-A bytes from the
    linked checker text. Each computation is local to the relevant rows.
    The capacity checker spans the end of chunk 92, all of 93, and the
    start of 94, including the bytes skipped by its success path. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64DeclineUnified X64DriverModeBytes X64SetupGuardBytes
  X64SetupStoreBytes X64SetupTailBytes X64CheckerCallBytes X64CheckerDispatch
  X64CheckModeBytes X64CheckACapBytes X64CapELF X64CheckAPinBytes
  X64LinkedBlocks X64CheckerGroup000 X64CheckerGroup004 X64CheckerGroup006
  X64CheckerGroup009 AguaLCheckerImage X64ReaderChunks.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64DeclineBytes X64DeclineUnified X64DriverModeBytes X64SetupGuardBytes
  X64SetupStoreBytes X64SetupTailBytes X64CheckerCallBytes X64CheckerDispatch
  X64CheckModeBytes X64CheckACapBytes X64CapELF X64CheckAPinBytes
  X64LinkedBlocks AguaLCheckerImage X64ReaderChunks.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderEntry.
Local Opaque checkerText.

Lemma slice b m start xs i width pos :
  BytesAt m (W (start + b)) xs -> start + Z.of_nat i = pos ->
  BytesAt m (W (b + pos)) (firstn width (skipn i xs)).
Proof.
  intros Loaded Position.
  pose proof (subpiece_loaded _ _ _ i width Loaded) as Read.
  unfold offset in Read. rewrite U_W, W_add_mod in Read.
  replace (start + b + Z.of_nat i) with (b + pos) in Read by lia. exact Read.
Qed.

Lemma octet m p xs i :
  BytesAt m p (map B xs) -> (i < List.length xs)%nat ->
  m (offset p i) = Some (B (nth i xs 0)).
Proof.
  intros Loaded Bound. apply Loaded. rewrite nth_error_map.
  assert (Read : nth_error xs i = Some (nth i xs 0)).
  { apply nth_error_nth'. exact Bound. }
  rewrite Read. reflexivity.
Qed.

Lemma rebased b pos i :
  offset (W (b + pos)) i = W (b + pos + Z.of_nat i).
Proof. unfold offset. now rewrite U_W, W_add_mod. Qed.

Lemma code_slice :
  firstn 140 (skipn 2445 (blockBytes X64CheckerBytes0043.linkedBlock)) =
  map B X64DeclineBytes.imageBytes.
Proof.
  change (firstn 140 (skipn 2445 (List.concat X64CheckerBytes0043.rows)) =
    map B X64DeclineBytes.imageBytes).
  vm_compute. reflexivity.
Qed.

Theorem code_image b m :
  BytesAt m (W (1500476+b)) checkerText -> CodeImage b m.
Proof.
  intros Loaded i Bound.
  pose proof (slice b m 1672617 _ 2445 140 1675062
    (chunk_0043 b m Loaded) ltac:(vm_compute; reflexivity)) as Read.
  rewrite code_slice in Read.
  unfold imagePC, startVirtual. rewrite <- rebased.
  exact (octet _ _ _ i Read Bound).
Qed.

Lemma mode_slice :
  firstn 38 (skipn 38 (blockBytes X64CheckerBytes0000.linkedBlock)) =
  map B modeBytes.
Proof.
  change (firstn 38 (skipn 38 (List.concat X64CheckerBytes0000.rows)) =
    map B modeBytes).
  vm_compute. reflexivity.
Qed.

Theorem mode_image b m :
  BytesAt m (W (1500476+b)) checkerText -> ModeImage b m.
Proof.
  intros Loaded i Bound.
  pose proof (slice b m 1500476 _ 38 38 1500514
    (chunk_0000 b m Loaded) ltac:(vm_compute; reflexivity)) as Read.
  rewrite mode_slice in Read. rewrite mode_address, <- rebased.
  exact (octet _ _ _ i Read Bound).
Qed.

Lemma guard_slice :
  firstn 39 (skipn 2881 (blockBytes X64CheckerBytes0043.linkedBlock)) =
  map B guardBytes.
Proof.
  change (firstn 39 (skipn 2881 (List.concat X64CheckerBytes0043.rows)) =
    map B guardBytes).
  vm_compute. reflexivity.
Qed.

Theorem guard_image b m :
  BytesAt m (W (1500476+b)) checkerText -> GuardImage b m.
Proof.
  intros Loaded i Bound.
  pose proof (slice b m 1672617 _ 2881 39 1675498
    (chunk_0043 b m Loaded) ltac:(vm_compute; reflexivity)) as Read.
  rewrite guard_slice in Read. rewrite guard_address, <- rebased.
  exact (octet _ _ _ i Read Bound).
Qed.

Lemma dispatch_slice :
  firstn 62 (skipn 2394 (blockBytes X64CheckerBytes0065.linkedBlock)) =
  dispatchBytes.
Proof.
  change (firstn 62 (skipn 2394 (List.concat X64CheckerBytes0065.rows)) =
    dispatchBytes).
  vm_compute. reflexivity.
Qed.

Theorem dispatch_image b m :
  BytesAt m (W (1500476+b)) checkerText -> BytesAt m (enterPC b) dispatchBytes.
Proof.
  intro Loaded. rewrite <- dispatch_slice.
  exact (slice b m 1761080 _ 2394 62 1763474
    (chunk_0065 b m Loaded) ltac:(vm_compute; reflexivity)).
Qed.

Lemma check_head_slice :
  firstn 31 (skipn 1668 (blockBytes X64CheckerBytes0099.linkedBlock)) =
  map B checkHeadBytes.
Proof.
  change (firstn 31 (skipn 1668 (List.concat X64CheckerBytes0099.rows)) =
    map B checkHeadBytes).
  vm_compute. reflexivity.
Qed.

Lemma check_three_slice :
  firstn 33 (skipn 1724 (blockBytes X64CheckerBytes0099.linkedBlock)) =
  map B checkThreeBytes.
Proof.
  change (firstn 33 (skipn 1724 (List.concat X64CheckerBytes0099.rows)) =
    map B checkThreeBytes).
  vm_compute. reflexivity.
Qed.

Theorem check_mode_image b m :
  BytesAt m (W (1500476+b)) checkerText -> CheckModeImage b m.
Proof.
  intro Loaded. pose proof (chunk_0099 b m Loaded) as Chunk.
  split.
  - rewrite <- check_head_slice.
    exact (slice b m 1842600 _ 1668 31 1844268 Chunk ltac:(vm_compute; reflexivity)).
  - rewrite check_mode_address, <- check_three_slice.
    replace (b + 1844268 + Z.of_nat 56) with (b + 1844324) by lia.
    exact (slice b m 1842600 _ 1724 33 1844324 Chunk ltac:(vm_compute; reflexivity)).
Qed.

Lemma cap_slice :
  firstn 42 (skipn 1807 (blockBytes X64CheckerBytes0099.linkedBlock)) =
  map B checkACapBytes.
Proof.
  change (firstn 42 (skipn 1807 (List.concat X64CheckerBytes0099.rows)) =
    map B checkACapBytes).
  vm_compute. reflexivity.
Qed.

Theorem cap_image b m :
  BytesAt m (W (1500476+b)) checkerText -> CapImage b m.
Proof.
  intro Loaded. unfold CapImage. rewrite <- cap_slice.
  exact (slice b m 1842600 _ 1807 42 1844407
    (chunk_0099 b m Loaded) ltac:(vm_compute; reflexivity)).
Qed.

Lemma cap_append b m p q xs ys :
  BytesAt m (W (b + p)) xs -> BytesAt m (W (b + q)) ys ->
  p + Z.of_nat (List.length xs) = q ->
  BytesAt m (W (b + p)) (xs ++ ys).
Proof.
  intros Left Right Position i x Read.
  destruct (Nat.ltb i (List.length xs)) eqn:Side.
  - apply Nat.ltb_lt in Side. apply Left. rewrite nth_error_app1 in Read by exact Side. exact Read.
  - apply Nat.ltb_ge in Side. rewrite nth_error_app2 in Read by exact Side.
    pose proof (Right _ _ Read) as Cell.
    assert (Start : offset (W (b + p)) (List.length xs) = W (b + q)).
    { rewrite rebased. f_equal. lia. }
    rewrite <- Start, offset_add in Cell.
    replace (List.length xs + (i - List.length xs))%nat with i in Cell by lia.
    exact Cell.
Qed.

Definition capFirst := firstn 878 (skipn 1703 (blockBytes X64CheckerBytes0092.linkedBlock)).
Definition capMiddle := blockBytes X64CheckerBytes0093.linkedBlock.
Definition capLast := firstn 2153 (skipn 0 (blockBytes X64CheckerBytes0094.linkedBlock)).

Lemma cap_first_end : 1825663 + Z.of_nat (List.length capFirst) = 1826541.
Proof.
  change (1825663 + Z.of_nat
    (List.length (firstn 878 (skipn 1703 (List.concat X64CheckerBytes0092.rows)))) = 1826541).
  vm_compute. reflexivity.
Qed.

Lemma cap_middle_end : 1826541 + Z.of_nat (List.length capMiddle) = 1830125.
Proof.
  change (1826541 + Z.of_nat (List.length (List.concat X64CheckerBytes0093.rows)) = 1830125).
  vm_compute. reflexivity.
Qed.

(** Compare the complete octet list using the same verified boolean
    comparator as cap_body_elf. This keeps large byte values out of the
    normal form of the equality proof. *)
Lemma cap_octets : map UB (capFirst ++ capMiddle ++ capLast) = capELFOctets.
Proof.
  apply same_octets_sound.
  change (sameOctets (map UB
    (firstn 878 (skipn 1703 (List.concat X64CheckerBytes0092.rows)) ++
     List.concat X64CheckerBytes0093.rows ++
     firstn 2153 (skipn 0 (List.concat X64CheckerBytes0094.rows)))) capELFOctets = true).
  vm_compute. reflexivity.
Qed.

Theorem cap_body_image b m :
  BytesAt m (W (1500476+b)) checkerText -> BytesAt m (capPC b) (map B capELFOctets).
Proof.
  intro Loaded.
  assert (Head : BytesAt m (W (b + 1825663)) capFirst).
  { unfold capFirst. exact (slice b m 1823960 _ 1703 878 1825663
      (chunk_0092 b m Loaded) ltac:(vm_compute; reflexivity)). }
  assert (Body : BytesAt m (W (b + 1826541)) capMiddle).
  { rewrite (Z.add_comm b 1826541). unfold capMiddle. exact (chunk_0093 b m Loaded). }
  assert (Last : BytesAt m (W (b + 1830125)) capLast).
  { unfold capLast. exact (slice b m 1830125 _ 0 2153 1830125
      (chunk_0094 b m Loaded) ltac:(vm_compute; reflexivity)). }
  rewrite <- cap_octets, octets_roundtrip.
  exact (cap_append b m _ _ _ _ Head
    (cap_append b m _ _ _ _ Body Last cap_middle_end) cap_first_end).
Qed.

Lemma pin_slice :
  firstn 177 (skipn 1849 (blockBytes X64CheckerBytes0099.linkedBlock)) =
  map B checkAPinBytes.
Proof.
  change (firstn 177 (skipn 1849 (List.concat X64CheckerBytes0099.rows)) =
    map B checkAPinBytes).
  vm_compute. reflexivity.
Qed.

Theorem pin_image b m :
  BytesAt m (W (1500476+b)) checkerText -> PinImage b m.
Proof.
  intro Loaded. unfold PinImage, afterCapCall.
  rewrite cap_address, <- pin_slice.
  replace (b + 1844407 + Z.of_nat 42) with (b + 1844449) by lia.
  exact (slice b m 1842600 _ 1849 177 1844449
    (chunk_0099 b m Loaded) ltac:(vm_compute; reflexivity)).
Qed.

End X64ReaderEntry.
