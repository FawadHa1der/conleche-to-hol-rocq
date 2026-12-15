(** An extra six-byte ELF slice at the caller's continuation.
    It is outside the masked checker image and the ABI footprints. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64AbiOverlay
  X64TextImage X64CallHoare X64CheckerELFBytes X64ELFMapping X64ELFRelocations
  X64ELFContent X64ELFMainCall X64MainMoves AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLBufferCall AguaLELFMainCall AguaLELFMainImage.
Import X64Words X64 X64Memory X64SetupStoreBytes X64AbiOverlay X64TextImage
  X64CallHoare X64CheckerELFBytes X64ELFMapping X64ELFRelocations X64ELFContent
  X64ELFMainCall X64MainMoves AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLBufferCall AguaLELFMainCall AguaLELFMainImage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFCallerImage.

Definition callerBytes other text pins :=
  mainBytes (putSlice 1494953 moves other) text pins.

Lemma moves_size : Z.of_nat (List.length moves) = 6.
Proof. reflexivity. Qed.
Local Opaque moves header relas dynamic mainCall pinPointer.

Lemma caller_slice other text pins :
  Z.of_nat (List.length pins) = 1441908 ->
  FileAt (callerBytes other text pins) 1494953 moves.
Proof.
  intro Length. unfold FileAt, callerBytes, mainBytes, checkerFileBytes. cbn [octet extent].
  rewrite moves_size. split; [lia|]. split; [lia|]. intros i x At.
  assert (Bound : (i < List.length moves)%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  pose proof moves_size. pose proof call_size. pose proof relas_length. pose proof header_length.
  rewrite put_before by lia. rewrite put_before by lia.
  rewrite put_after by lia. rewrite put_after by lia.
  rewrite put_after by lia. rewrite put_after by lia. now apply put_hit.
Qed.

Lemma installed_moves f text bias value old :
  CheckerFile f text -> FileAt f 1494953 moves ->
  0 <= bias -> 2642696 + bias < wordModulus ->
  BytesAt (install f bias value old) (returnPC bias) moves.
Proof.
  intros FileOK [_ [_ Read]] Low High i x At.
  assert (Bound : (i < List.length moves)%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  pose proof moves_size. rewrite (installed _ _ _ _ _ _ FileOK).
  unfold offset, returnPC. rewrite (U_W (1499049 + bias)), W_add_mod.
  rewrite (U_W (1499049 + bias + Z.of_nat i)), Z.mod_small by lia.
  rewrite relocate_outside.
  - rewrite executable_mapping by lia.
    replace (1499049 + bias + Z.of_nat i - bias - 4096) with (1494953 + Z.of_nat i) by lia.
    exact (f_equal (@Some byte) (Read _ _ At)).
  - intros slot Member. pose proof (checker_relocations slot Member). lia.
Qed.

Theorem loaded_moves f text pins bias value base size ip sp input d :
  MainFile f text pins -> FileAt f 1494953 moves ->
  0 <= bias -> 2642696 + bias <= Z.of_nat base ->
  (base + size <= ip)%nat -> (ip + List.length input + 24 <= sp)%nat ->
  Z.of_nat (sp + 8) < wordModulus ->
  let before := prior f bias value base size ip sp input d in
  let initial := callState before (returnPC bias) in
  BytesAt (dmem initial) (returnPC bias) moves /\
  TextApart (1499049 + bias) (List.length moves)
    base size ip (List.length input) (pinPointer bias) (List.length pins) sp.
Proof.
  intros [FileOK _ _ _ Length] Read Low Image Region Input Top before initial.
  pose proof moves_size as Size. pose proof (pin_address bias Low) as Pin.
  split.
  - assert (Stored : dmem initial =
      store 8 (dmem before) (address sp) (U (returnPC bias))).
    { unfold initial, callState, before. rewrite call_slot. reflexivity. }
    rewrite Stored. intros i b At.
    assert (Bound : (i < List.length moves)%nat).
    { apply nth_error_Some. rewrite At. discriminate. }
    rewrite store_word_frame.
    + exact (installed_moves f text bias value (putBuffer ip input (blank base size sp (dmem d)))
        FileOK Read Low ltac:(lia) i b At).
    + intros j J Eq. rewrite address_offset in Eq. apply (f_equal U) in Eq.
      rewrite address_value in Eq by lia.
      unfold offset, returnPC in Eq. rewrite (U_W (1499049 + bias)), W_add_mod in Eq.
      rewrite U_W, Z.mod_small in Eq by lia. lia.
  - intros x At. unfold AbiAddress in At. rewrite address_value by lia. lia.
Qed.

End AguaLELFCallerImage.
Print Assumptions AguaLELFCallerImage.caller_slice.
Print Assumptions AguaLELFCallerImage.loaded_moves.
