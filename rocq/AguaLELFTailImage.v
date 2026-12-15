(** An extra 28-byte ELF slice at the caller's continuation.
    It is outside the masked checker image and the ABI footprints. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64AbiOverlay
  X64TextImage X64CallHoare X64CheckerELFBytes X64ELFMapping X64ELFRelocations
  X64ELFContent X64ELFMainCall X64MainTail AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLBufferCall AguaLELFMainCall AguaLELFMainImage.
Import X64Words X64 X64Memory X64SetupStoreBytes X64AbiOverlay X64TextImage
  X64CallHoare X64CheckerELFBytes X64ELFMapping X64ELFRelocations X64ELFContent
  X64ELFMainCall X64MainTail AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLBufferCall AguaLELFMainCall AguaLELFMainImage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFTailImage.

Definition tailBytes other text pins :=
  mainBytes (putSlice 1494953 continuation other) text pins.

Lemma continuation_size : Z.of_nat (List.length continuation) = 28.
Proof. reflexivity. Qed.
Local Opaque continuation header relas dynamic mainCall pinPointer.

Lemma tail_slice other text pins :
  Z.of_nat (List.length pins) = 1441908 ->
  FileAt (tailBytes other text pins) 1494953 continuation.
Proof.
  intro Length. unfold FileAt, tailBytes, mainBytes, checkerFileBytes. cbn [octet extent].
  rewrite continuation_size. split; [lia|]. split; [lia|]. intros i x At.
  assert (Bound : (i < List.length continuation)%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  pose proof continuation_size. pose proof call_size. pose proof relas_length. pose proof header_length.
  rewrite put_before by lia. rewrite put_before by lia.
  rewrite put_after by lia. rewrite put_after by lia.
  rewrite put_after by lia. rewrite put_after by lia. now apply put_hit.
Qed.

Lemma installed_continuation f text bias value old :
  CheckerFile f text -> FileAt f 1494953 continuation ->
  0 <= bias -> 2642696 + bias < wordModulus ->
  BytesAt (install f bias value old) (returnPC bias) continuation.
Proof.
  intros FileOK [_ [_ Read]] Low High i x At.
  assert (Bound : (i < List.length continuation)%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  pose proof continuation_size. rewrite (installed _ _ _ _ _ _ FileOK).
  unfold offset, returnPC. rewrite (U_W (1499049 + bias)), W_add_mod.
  rewrite (U_W (1499049 + bias + Z.of_nat i)), Z.mod_small by lia.
  rewrite relocate_outside.
  - rewrite executable_mapping by lia.
    replace (1499049 + bias + Z.of_nat i - bias - 4096) with (1494953 + Z.of_nat i) by lia.
    exact (f_equal (@Some byte) (Read _ _ At)).
  - intros slot Member. pose proof (checker_relocations slot Member). lia.
Qed.

Theorem loaded_continuation f text pins bias value base size ip sp input d :
  MainFile f text pins -> FileAt f 1494953 continuation ->
  0 <= bias -> 2642696 + bias <= Z.of_nat base ->
  (base + size <= ip)%nat -> (ip + List.length input + 24 <= sp)%nat ->
  Z.of_nat (sp + 8) < wordModulus ->
  let before := prior f bias value base size ip sp input d in
  let initial := callState before (returnPC bias) in
  BytesAt (dmem initial) (returnPC bias) continuation /\
  TextApart (1499049 + bias) (List.length continuation)
    base size ip (List.length input) (pinPointer bias) (List.length pins) sp.
Proof.
  intros [FileOK _ _ _ Length] Read Low Image Region Input Top before initial.
  pose proof continuation_size as Size. pose proof (pin_address bias Low) as Pin.
  split.
  - assert (Stored : dmem initial =
      store 8 (dmem before) (address sp) (U (returnPC bias))).
    { unfold initial, callState, before. rewrite call_slot. reflexivity. }
    rewrite Stored. intros i b At.
    assert (Bound : (i < List.length continuation)%nat).
    { apply nth_error_Some. rewrite At. discriminate. }
    rewrite store_word_frame.
    + exact (installed_continuation f text bias value (putBuffer ip input (blank base size sp (dmem d)))
        FileOK Read Low ltac:(lia) i b At).
    + intros j J Eq. rewrite address_offset in Eq. apply (f_equal U) in Eq.
      rewrite address_value in Eq by lia.
      unfold offset, returnPC in Eq. rewrite (U_W (1499049 + bias)), W_add_mod in Eq.
      rewrite U_W, Z.mod_small in Eq by lia. lia.
  - intros x At. unfold AbiAddress in At. rewrite address_value by lia. lia.
Qed.

(** The 48 bytes may be chosen arbitrarily. The save image starts
    8 bytes above the return slot plus 328 bytes of local variables. *)
Definition framed sp save d :=
  setMem d (putBuffer (sp+336) save (dmem d)).

Theorem loaded_save f text pins bias value base size ip sp input save d :
  MainFile f text pins -> (List.length save = 48)%nat ->
  0 <= bias -> 2642696 + bias <= Z.of_nat base ->
  (base + size <= ip)%nat -> (ip + List.length input + 24 <= sp)%nat ->
  Z.of_nat (sp + 384) < wordModulus ->
  let before := prior f bias value base size ip sp input (framed sp save d) in
  let initial := callState before (returnPC bias) in
  BytesAt (dmem initial) (address (sp+336)) save /\
  TextApart (Z.of_nat (sp+336)) (List.length save)
    base size ip (List.length input) (pinPointer bias) (List.length pins) sp.
Proof.
  intros [FileOK _ _ _ Length] Size Low Image Region Input Top before initial.
  pose proof (pin_address bias Low) as Pin.
  split.
  - assert (Stored : dmem initial =
      store 8 (dmem before) (address sp) (U (returnPC bias))).
    { unfold initial, callState, before. rewrite call_slot. reflexivity. }
    rewrite Stored. intros i b At.
    assert (Bound : (i < List.length save)%nat).
    { apply nth_error_Some. rewrite At. discriminate. }
    rewrite address_offset, store_word_frame.
    + unfold before. rewrite (external_byte f text bias value base size ip sp input (framed sp save d) (sp+336+i) FileOK) by lia.
      rewrite buffer_outside by lia. unfold blank. rewrite address_value by lia.
      rewrite Nat2Z.id. cbv zeta.
      rewrite (proj2 (Nat.ltb_ge (sp+336+i) (base+size)) ltac:(lia)),
        (proj2 (Nat.ltb_ge (sp+336+i) (sp+8)) ltac:(lia)).
      rewrite !Bool.andb_false_r. cbn [Bool.orb dmem framed setMem].
      apply buffer_byte; [lia|exact At].
    + intros j J Eq. rewrite address_offset in Eq. apply (f_equal U) in Eq.
      rewrite !address_value in Eq by lia. lia.
  - intros x At. unfold AbiAddress in At. rewrite address_value by lia. lia.
Qed.

End AguaLELFTailImage.
Print Assumptions AguaLELFTailImage.loaded_save.
Print Assumptions AguaLELFTailImage.tail_slice.
Print Assumptions AguaLELFTailImage.loaded_continuation.
