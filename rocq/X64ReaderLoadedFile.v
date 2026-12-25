(** Bytewise boundary for the archived image. The input is any file.
    Reconstruct the fixed regions, the sparse request pieces and the
    checked pin prefix. No enumeration of the 1,420,533-byte tail. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64ELFMapping X64ELFSparse
  X64ELFRequestPieces X64CallerBytes X64OutputServiceModel
  AguaLELFWholeImage AguaLCheckerImage AguaLELFPrintRequest
  AguaLELFRequestImage AguaLCheckLoadedPins AguaCheckerInlinedData
  X64ReaderLoadedReturn X64ReaderLoadedPins.
Import X64Words X64ELFMapping X64ELFSparse X64ELFRequestPieces
  X64CallerBytes X64OutputServiceModel AguaLELFWholeImage
  AguaLCheckerImage AguaLELFRequestImage AguaLCheckLoadedPins
  X64ReaderLoadedReturn X64ReaderLoadedPins.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderLoadedFile.

Local Opaque checkerText pieces AguaCheckerInlinedData0001.

Definition assemble (f : file) := linked (octet (withHeader f)).

Lemma pin_region f p :
  12400 <= p < 1454308 -> octet (assemble f) p = octet (withHeader f) p.
Proof.
  intro Range. exact (rebuild_pins pieces (octet (withHeader f)) checkerText p
    layout checker_extent Range).
Qed.

Lemma assembled_header f : FileAt (assemble f) 12400 AguaCheckerInlinedData0001.
Proof.
  split; [lia|]. split.
  - change (12400 + Z.of_nat (List.length AguaCheckerInlinedData0001) <= 2711704).
    rewrite pin_rom_size. lia.
  - intros i b Hit.
    assert (Upper : (i < List.length AguaCheckerInlinedData0001)%nat).
    { apply nth_error_Some. rewrite Hit. discriminate. }
    apply Nat2Z.inj_lt in Upper. rewrite pin_rom_size in Upper.
    rewrite pin_region by lia. exact (proj2 (proj2 (X64ReaderLoadedPins.header f)) i b Hit).
Qed.

Lemma retained f : remainder (assemble f) = remainder f.
Proof.
  unfold remainder,slice. apply same_region. intros p Range.
  rewrite Z2Nat.id in Range by lia.
  rewrite pin_region by lia. apply outside_header. lia.
Qed.

Lemma assembled_pins f :
  filePins (assemble f) = AguaCheckerInlinedData0001 ++ remainder f.
Proof.
  rewrite (split_pins _ (assembled_header f)) by (change (1454308 <= 2711704); lia).
  now rewrite retained.
Qed.

Local Opaque linked filePins.

(** The image and header are established for the assembled file. The
    second linking in Observed leaves every file byte in place. *)
Theorem assembled_default f (value : Z -> word) input rs d target :
  Z.of_nat (List.length input) <= 64110976827376 ->
  value 2642560 <> value 2642472 ->
  extent (linked (octet (assemble f))) = extent (assemble f) /\
  (forall p, octet (linked (octet (assemble f))) p = octet (assemble f) p) /\
  Observed (assemble f) value input (W 0) rs d target (model value).
Proof.
  intros Space Distinct. destruct (linked_image (octet (withHeader f))) as [Good Phase].
  exact (original_default (assemble f) value input rs d target
    Space Distinct Good Phase (assembled_header f)).
Qed.

End X64ReaderLoadedFile.
Print Assumptions ConLeche.X64ReaderLoadedFile.X64ReaderLoadedFile.pin_region
  ConLeche.X64ReaderLoadedFile.X64ReaderLoadedFile.assembled_header
  ConLeche.X64ReaderLoadedFile.X64ReaderLoadedFile.retained
  ConLeche.X64ReaderLoadedFile.X64ReaderLoadedFile.assembled_pins
  ConLeche.X64ReaderLoadedFile.X64ReaderLoadedFile.assembled_default.
