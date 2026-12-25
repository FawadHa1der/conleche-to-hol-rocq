(** A concrete family of linked images. Keep every byte of the file's
    pin buffer outside the checked header. If it already contains the
    expected header, placing the bytes preserves the entire file. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64CallHoare
  X64ELFMainCall X64ELFMapping X64PrintGuard X64OutputSteps X64OutputBytes X64OutputPaths
  X64OutputReturn X64CallerExecution X64CallerBytes X64OutputData
  X64PLTImage X64PLTExecution X64PLTDispatch X64PLTSymbols
  AguaLELFMainCall AguaLELFCallerStack AguaLELFCallerReady AguaLELFChecker
  AguaLELFWholeImage AguaLELFPLT AguaLCheckerImage AguaLNumericChecker
  AguaLProcessStatus AguaLPendingDriver AguaLDriverPhaseHeap AguaLSourceOutput
  AguaLELFSourceOutput AguaLPrintedArgs.
Import X64Words X64 X64ExecutionBound X64CallHoare
  X64ELFMainCall X64ELFMapping X64PrintGuard X64OutputSteps X64OutputBytes X64OutputPaths
  X64OutputReturn X64CallerExecution X64CallerBytes X64OutputData
  X64PLTImage X64PLTExecution X64PLTDispatch X64PLTSymbols
  AguaLELFMainCall AguaLELFCallerStack AguaLELFCallerReady AguaLELFChecker
  AguaLELFWholeImage AguaLELFPLT AguaLCheckerImage AguaLNumericChecker
  AguaLProcessStatus AguaLPendingDriver AguaLDriverPhaseHeap AguaLSourceOutput
  AguaLELFSourceOutput AguaLPrintedArgs.
From ConLeche Require Import X64OutputBoundary X64MainReturnFrame AguaLPhysicalLayout.
Import X64OutputBoundary X64MainReturnFrame AguaLPhysicalLayout.
From ConLeche Require Import X64Abi X64NumericExecution X64MainMoves X64StoreNumericSplit X64MatchedSegment
  X64ReaderNumericTrace X64ReaderInputs X64ReaderLoadedTrace X64DriverNumericOrder
  X64OutputExecution X64OutputService X64OutputServiceModel
  AguaLInitialReaderAbi AguaLAbiCall AguaLCheckerABIResult AguaLELFWholeGuard
  AguaLELFOutput AguaLELFCallerOutput AguaLELFPrintRequest AguaLELFPrintBytes
  AguaLELFRequestImage AguaLELFCallerWord AguaLELFMainReturn AguaCheckerInlinedData.
Import X64Abi X64NumericExecution X64MainMoves X64StoreNumericSplit X64MatchedSegment
  X64ReaderNumericTrace X64ReaderInputs X64ReaderLoadedTrace X64DriverNumericOrder
  X64OutputExecution X64OutputService X64OutputServiceModel
  AguaLInitialReaderAbi AguaLAbiCall AguaLCheckerABIResult AguaLELFWholeGuard
  AguaLELFOutput AguaLELFCallerOutput AguaLELFPrintRequest AguaLELFPrintBytes
  AguaLELFRequestImage AguaLELFCallerWord AguaLELFMainReturn.
From ConLeche Require Import X64ReaderLoadedCall.
Import X64ReaderLoadedCall.
From ConLeche Require Import AguaLCheckLoadedPins X64ELFContent X64ReaderLoadedReturn.
Import AguaLCheckLoadedPins X64ELFContent X64ReaderLoadedReturn.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderLoadedPins.

Local Opaque AguaCheckerInlinedData0001 linked.

Definition withHeader f :=
  File 2711704 (putSlice 12400 AguaCheckerInlinedData0001 (octet f)).

Lemma header f : FileAt (withHeader f) 12400 AguaCheckerInlinedData0001.
Proof.
  split; [lia|]. split.
  - cbn [withHeader extent]. rewrite pin_rom_size. lia.
  - intros i x Read. exact (put_hit 12400 _ (octet f) i x Read).
Qed.

Lemma outside_header f p :
  p < 12400 \/ 33775 <= p -> octet (withHeader f) p = octet f p.
Proof.
  intros [Before|After]; unfold withHeader; cbn [octet].
  - apply put_before. exact Before.
  - apply put_after. rewrite pin_rom_size. lia.
Qed.

Lemma existing f p :
  FileAt f 12400 AguaCheckerInlinedData0001 ->
  octet (withHeader f) p = octet f p.
Proof.
  intros [_ [_ Read]]. unfold withHeader. cbn [octet].
  unfold putSlice. destruct (p <? 12400) eqn:E; [reflexivity|].
  apply Z.ltb_ge in E.
  destruct (nth_error AguaCheckerInlinedData0001 (Z.to_nat (p-12400))) as [b|] eqn:At;
    [|reflexivity].
  specialize (Read _ _ At). rewrite Z2Nat.id in Read by lia.
  replace (12400 + (p-12400)) with p in Read by lia. symmetry. exact Read.
Qed.

Lemma joined_bytes f xs :
  FileAt f 12400 xs -> Z.of_nat (List.length xs) = 1441908 ->
  filePins f = xs.
Proof.
  intros Valid Length. unfold filePins,slice.
  rewrite <- Length, Nat2Z.id. exact (region_exact _ _ _ Valid).
Qed.

Definition remainder f := slice f 33775 1420533.
Local Opaque slice filePins.
Theorem split_pins f :
  FileAt f 12400 AguaCheckerInlinedData0001 -> 1454308 <= extent f ->
  filePins f = AguaCheckerInlinedData0001 ++ remainder f.
Proof.
  intros Read EndAt. unfold remainder. apply joined_bytes.
  - apply file_join; [exact Read|]. rewrite pin_rom_size.
    apply slice_at; lia.
  - rewrite List.app_length, Nat2Z.inj_add, pin_rom_size, slice_length by lia. lia.
Qed.

Corollary linked_default f (value : Z -> word) input rs d target :
  Z.of_nat (List.length input) <= 64110976827376 ->
  value 2642560 <> value 2642472 ->
  Observed (withHeader f) value input (W 0) rs d target (model value).
Proof.
  intros Space Distinct.
  exact (default_model (withHeader f) value input rs d target (remainder (withHeader f))
    Space (split_pins _ (header f) ltac:(cbn [extent withHeader];lia)) Distinct).
Qed.

Corollary original_default f (value : Z -> word) input rs d target :
  Z.of_nat (List.length input) <= 64110976827376 ->
  value 2642560 <> value 2642472 ->
  AguaLELFPrintRequest.Image f -> FileAt f 1494802 phaseAText ->
  FileAt f 12400 AguaCheckerInlinedData0001 ->
  extent (linked (octet f)) = extent f /\
  (forall p, octet (linked (octet f)) p = octet f p) /\
  Observed f value input (W 0) rs d target (model value).
Proof.
  intros Space Distinct Good Phase Header.
  destruct (linked_exact _ Good Phase) as [Length Same].
  split; [exact Length|]. split; [exact Same|].
  pose proof (exact_extent _ _ (checker_slices_at _ _ (proj1 Good))) as Size.
  exact (default_model f value input rs d target (remainder f) Space
    (split_pins _ Header ltac:(rewrite Size;lia)) Distinct).
Qed.
End X64ReaderLoadedPins.
Print Assumptions ConLeche.X64ReaderLoadedPins.X64ReaderLoadedPins.header
  ConLeche.X64ReaderLoadedPins.X64ReaderLoadedPins.outside_header
  ConLeche.X64ReaderLoadedPins.X64ReaderLoadedPins.existing
  ConLeche.X64ReaderLoadedPins.X64ReaderLoadedPins.joined_bytes
  ConLeche.X64ReaderLoadedPins.X64ReaderLoadedPins.split_pins
  ConLeche.X64ReaderLoadedPins.X64ReaderLoadedPins.linked_default
  ConLeche.X64ReaderLoadedPins.X64ReaderLoadedPins.original_default.
