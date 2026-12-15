(** An indexed scan history of all record kinds determines the same
    frontend state as both source parsers. In particular, the zero
    endpoint means the last line lacks a newline, whereas an endpoint
    at the buffer length must process the empty suffix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend ScanTypes Scan ScanCursor ScanCursorResult
  ScanCursorLineForward ScanFastLineNatural ExportC ExportLocated ExportByteLines
  ExportFastDriver ExportFastFeed ExportFastChunks X64Words AguaL AguaLAbiInitialHeap AguaLFrontInputList
  AguaLFrontAllFileInput AguaLFrontAllFileRecord.
Import ListNotations X64Words AguaLAbiInitialHeap AguaLFrontInputList
  AguaLFrontAllFileInput AguaLFrontAllFileRecord.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontAllFileFast.

Local Opaque Scan.naiveLine ScanFastLineNatural.scanLineFwd ExportC.applyLine.
Local Lemma same_success (st out : StateD) :
  (@inr ExportLocated.Failure StateD st = inr out) <->
  (@inr ExportC.Failure StateD st = inr out).
Proof.
  split; intro H; injection H as Eq; subst out; reflexivity.
Qed.

Theorem byte_lines input cursor records :
  AllFileInputLines input cursor records ->
  forall st number out,
    ExportByteLines.parseLines st (skipn cursor input) number = inr out <->
    applyAllFileLines st records = inr out.
Proof.
  intro History. induction History as
    [cursor Done|cursor record Inside Last|cursor record ending rest Inside Nonzero Line Tail IH];
    intros st number out.
  - rewrite (ScanCursor.suffix_end input cursor Done), ExportByteLines.empty.
    apply same_success.
  - rewrite ExportByteLines.source, <- ScanFastLineNatural.refines, Last.
    unfold ExportFastDriver.applyRecord.
    cbn [ScanCursorLineForward.eraseLine applyAllFileLines].
    destruct (ExportC.applyLine st (allFileScanLine record));
      [split; discriminate|apply same_success].
  - destruct (all_file_scan_progress input cursor record ending Inside Line)
      as [Zero|Bounds]; [contradiction|].
    assert (Advance : (List.length (skipn ending input) <? List.length (skipn cursor input)) = true).
    { apply Nat.ltb_lt. rewrite !length_skipn. lia. }
    destruct ending as [|last]; [contradiction|].
    rewrite ExportByteLines.source, <- ScanFastLineNatural.refines, Line.
    unfold ExportFastDriver.applyRecord.
    cbn [ScanCursorLineForward.eraseLine applyAllFileLines].
    destruct (ExportC.applyLine st (allFileScanLine record)) as [reason|next];
      [split; discriminate|].
    rewrite Advance. apply IH.
Qed.

Definition octets (input : list byte) := map (fun b => Z.to_nat (UB b)) input.

(** The frontend observes the caller's input array at 243. The separate
    pin buffer at 244 does not contribute to the bytes being parsed. *)
Lemma initial_octets t input pins :
  frontInput (initialHeap t input pins) = octets input.
Proof.
  change (octets (AguaL.bytes (initialHeap t input pins) inputArray) = octets input).
  rewrite initial_heap_bytes_input. reflexivity.
Qed.

Lemma octets_range input : Forall (fun c => c < 256) (octets input).
Proof.
  unfold octets. induction input as [|b rest IH]; cbn [map]; constructor.
  - pose proof (UB_range b). lia.
  - exact IH.
Qed.

Lemma address_space : Z.of_nat ExportLocated.addressSpace = wordModulus.
Proof.
  unfold ExportLocated.addressSpace. rewrite Nat2Z.inj_pow. reflexivity.
Qed.

Local Opaque ExportLocated.addressSpace ExportFastDriver.parseChunksAt ExportFastDriver.parseBytesAt.

Definition Parsed input out :=
  ExportByteLines.parseLines StateD_init (octets input) 0 = inr out /\
  ExportFastDriver.parseBytes (octets input) = inr out /\
  forall chunks, concatBytes chunks = octets input ->
    ExportFastDriver.parseChunks chunks = inr out.

Theorem fast input records out :
  (Z.of_nat (List.length input) < wordModulus)%Z ->
  AllFileInputLines (octets input) 0 records ->
  applyAllFileLines StateD_init records = inr out ->
  Parsed input out.
Proof.
  intros Size History Applied.
  pose proof (proj2 (byte_lines _ _ _ History StateD_init 0 out) Applied) as Whole.
  assert (Fit : List.length (octets input) < ExportLocated.addressSpace).
  { unfold octets. rewrite length_map. apply Nat2Z.inj_lt. rewrite address_space. exact Size. }
  split; [exact Whole|]. split.
  - exact (proj2 (ExportFastFeed.bytes_accepted ExportLocated.addressSpace _ out (octets_range input))
      (conj Fit Whole)).
  - intros chunks Bytes.
    assert (Range : Forall (fun c => c < 256) (concatBytes chunks)).
    { rewrite Bytes. exact (octets_range input). }
    apply (proj2 (ExportFastChunks.accepted _ chunks out ExportLocated.address_positive Range)).
    rewrite Bytes. exact (conj Fit Whole).
Qed.

End AguaLFrontAllFileFast.
Print Assumptions AguaLFrontAllFileFast.byte_lines.
Print Assumptions AguaLFrontAllFileFast.initial_octets.
Print Assumptions AguaLFrontAllFileFast.fast.
