(** The linked ELF as one file. Read the pin buffer and the unused
    interval between the return instructions and the test directly from
    the file. Neither interval has to be supplied separately. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64ELFSegments X64ELFMapping
  X64ELFContent X64ELFMainCall X64MainTail X64PrintGuard
  AguaLELFMainCall AguaLELFMainImage AguaLELFTailImage AguaLELFGuardImage.
Import X64Words X64 X64SetupStoreBytes X64ELFMapping X64ELFContent
  X64ELFMainCall X64MainTail X64PrintGuard AguaLELFMainCall
  AguaLELFMainImage AguaLELFTailImage AguaLELFGuardImage.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLELFWholeImage.

Local Lemma region_size f pos n : List.length (region f pos n) = n.
Proof.
  revert pos. induction n as [|n IH]; intro pos; [reflexivity|].
  cbn [region List.length]. now rewrite IH.
Qed.

Local Lemma region_read f pos n i x :
  nth_error (region f pos n) i = Some x -> octet f (pos + Z.of_nat i) = x.
Proof.
  revert pos i. induction n as [|n IH]; intros pos [|i] Read;
    cbn [region nth_error] in Read; try discriminate Read.
  - change (octet f (pos + 0) = x). rewrite Z.add_0_r.
    injection Read as Same. exact Same.
  - rewrite Nat2Z.inj_succ.
    replace (pos + Z.succ (Z.of_nat i)) with (pos + 1 + Z.of_nat i) by lia.
    exact (IH (pos + 1) i Read).
Qed.

(** Use binary lengths in the bounds proofs so the tactics need never
    unfold the list of over a million embedded bytes. *)
Definition slice f pos width := region f pos (Z.to_nat width).

Lemma slice_length f pos width :
  0 <= width -> Z.of_nat (List.length (slice f pos width)) = width.
Proof. intro Width. unfold slice. rewrite region_size. exact (Z2Nat.id _ Width). Qed.

Lemma slice_at f pos width :
  0 <= pos -> 0 <= width -> pos + width <= extent f ->
  FileAt f pos (slice f pos width).
Proof.
  intros Start Width EndAt. split; [exact Start|]. split.
  - now rewrite (slice_length f pos width Width).
  - exact (region_read f pos (Z.to_nat width)).
Qed.

Lemma file_join f pos xs ys :
  FileAt f pos xs ->
  FileAt f (pos + Z.of_nat (List.length xs)) ys ->
  FileAt f pos (xs ++ ys).
Proof.
  intros [Start [_ First]] [_ [EndAt Second]]. split; [exact Start|]. split.
  - rewrite List.app_length, Nat2Z.inj_add. lia.
  - intros i x Read. destruct (Nat.lt_ge_cases i (List.length xs)) as [Left|Right].
    + rewrite nth_error_app1 in Read by exact Left. exact (First i x Read).
    + rewrite nth_error_app2 in Read by exact Right.
      specialize (Second _ _ Read). rewrite Nat2Z.inj_sub in Second by exact Right.
      replace (pos + Z.of_nat (List.length xs) + (Z.of_nat i - Z.of_nat (List.length xs)))
        with (pos + Z.of_nat i) in Second by lia. exact Second.
Qed.

Definition filePins f := slice f 12400 1441908.
Definition fileGap f := slice f 1494981 731.
Local Opaque slice mainCall continuation guard.

Lemma file_pins_size f : Z.of_nat (List.length (filePins f)) = 1441908.
Proof. unfold filePins. apply slice_length. lia. Qed.
Lemma file_gap_size f : Z.of_nat (List.length (fileGap f)) = 731.
Proof. unfold fileGap. apply slice_length. lia. Qed.

Record GuardFile (f : file) (text : list byte) : Prop := {
  checker_slices_at : CheckerFile f text;
  caller_at : FileAt f 1494948 mainCall;
  continuation_at : FileAt f 1494953 continuation;
  guard_at : FileAt f 1495712 guard
}.

Theorem whole_slices f text :
  GuardFile f text -> Z.of_nat (List.length text) = 1132694 ->
  MainFile f text (filePins f) /\ FileAt f 1494953 (entryWindow (fileGap f)).
Proof.
  intros [Image Call Tail Guard] Size. pose proof (exact_extent _ _ Image) as Extent.
  split.
  - constructor; [exact Image|exact Size|exact Call| |apply file_pins_size].
    unfold filePins. apply slice_at; lia.
  - unfold entryWindow. apply file_join; [exact Tail|].
    rewrite continuation_size. change (FileAt f 1494981 (fileGap f ++ guard)).
    apply file_join.
    + unfold fileGap. apply slice_at; lia.
    + rewrite file_gap_size. exact Guard.
Qed.

(** Restoring the guard overlay to a file that already has the literal
    slices preserves the whole file, including bytes outside PT_LOAD.
    Equality is pointwise and requires no extensionality axiom. *)
Theorem whole_unchanged f text :
  GuardFile f text -> Z.of_nat (List.length text) = 1132694 ->
  let rebuilt := guardBytes (octet f) text (filePins f) (fileGap f) in
  extent rebuilt = extent f /\ forall p, octet rebuilt p = octet f p.
Proof.
  intros FileOK Size rebuilt.
  destruct (whole_slices f text FileOK Size) as [[Image _ Call Data _] Window].
  destruct Image as [Extent Head Dyn Rels Code].
  split; [symmetry; exact Extent|]. intro p.
  unfold rebuilt, guardBytes, mainBytes, checkerFileBytes. cbn [octet].
  apply unchanged; [exact Dyn|]. apply unchanged; [exact Code|].
  apply unchanged; [exact Rels|]. apply unchanged; [exact Head|].
  apply unchanged; [exact Call|]. apply unchanged; [exact Data|].
  apply unchanged; [exact Window|reflexivity].
Qed.

Local Lemma same_mapping f g segments va old :
  (forall p, octet f p = octet g p) ->
  mapByte segments f va old = mapByte segments g va old.
Proof.
  intro Same. induction segments as [|s rest IH]; [reflexivity|].
  cbn [mapByte]. rewrite Same, IH. reflexivity.
Qed.

(** Agreement includes all four load segments, zero-filled tails,
    resolver slots and memory outside the image, at every address. *)
Theorem whole_install_unchanged f text bias value old :
  GuardFile f text -> Z.of_nat (List.length text) = 1132694 ->
  let rebuilt := guardBytes (octet f) text (filePins f) (fileGap f) in
  forall p, install rebuilt bias value old p = install f bias value old p.
Proof.
  intros FileOK Size rebuilt p.
  pose proof (proj2 (whole_unchanged f text FileOK Size)) as Same.
  assert (Rebuilt : CheckerFile rebuilt text).
  { unfold rebuilt, guardBytes, mainBytes. apply checker_slices. exact Size. }
  rewrite (installed rebuilt text bias value old p Rebuilt),
    (installed f text bias value old p (checker_slices_at f text FileOK)).
  apply f_equal. exact (same_mapping rebuilt f _ _ _ Same).
Qed.

(** These four views hold simultaneously for the mapped file. The pins
    are read-only, the CALL, return window and checker are executable.
    The relocation resolver and pre-existing memory remain arbitrary. *)
Theorem whole_loaded f text bias value old :
  GuardFile f text -> Z.of_nat (List.length text) = 1132694 ->
  0 <= bias -> 2642696 + bias < wordModulus ->
  let m := install f bias value old in
  BytesAt m (W (12400 + bias)) (filePins f) /\
  BytesAt m (callPC bias) mainCall /\
  BytesAt m (returnPC bias) (entryWindow (fileGap f)) /\
  BytesAt m (W (1500476 + bias)) text.
Proof.
  intros FileOK Size Low High m.
  destruct (whole_slices f text FileOK Size) as [[Image _ Call Pins Length] Window].
  split; [exact (embedded_pins f text _ bias value old Image Pins Length Low High)|].
  split; [exact (embedded_call f text bias value old Image Call Low High)|].
  split.
  - exact (installed_guard f text bias value old _ (file_gap_size f) Image Window Low High).
  - exact (installed_text f text bias value old Image Size Low High).
Qed.

End AguaLELFWholeImage.
Print Assumptions
  AguaLELFWholeImage.whole_unchanged
  AguaLELFWholeImage.whole_install_unchanged
  AguaLELFWholeImage.whole_loaded.
