(** Match successful phase B calls with their source positions, including
    the original accumulator and the promoted pointer at enqueue time.
    A pending item refers to a prepared declaration, which may have come
    from the prelude. No one-to-one assumption about all declarations. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend X64Words X64CompilerBin AguaL AguaLAbiLayout AguaLArenaMemory
  AguaLArenaHandleBitOps AguaLFrontIdGet AguaLFrontAllFileFast AguaLFrontFullDeclarationArena
  AguaCheckerSourceProgram AguaCheckerEntryAfterFrontend AguaLPreparedSourceRows
  AguaLInstallRowReads AguaLInstallSourceRows AguaLInstallationCount
  AguaLPendingDecode AguaLPendingReads AguaLPendingMarker AguaLPendingPhaseB
  AguaLPendingDriver AguaLPendingSomeFrame
  ExportFastDriver SourceHoistDecodedIndex AguaLAbiInitialHeap
  AguaLFrontAllFileInput AguaLFrontAllFileRecord AguaLFrontTenSourceState
  AguaLFrontParamPutRoom AguaLRomNamesPins AguaCheckerReservedNameValues AguaCheckerTable
  AguaLPendingOriginStep AguaLPendingOriginFold AguaLPendingOriginDriver.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaMemory AguaLArenaHandleBitOps
  AguaLFrontAllFileFast AguaLFrontFullDeclarationArena AguaLPreparedSourceRows
  SourceHoistDecodedIndex AguaLAbiInitialHeap AguaLFrontAllFileInput AguaLFrontAllFileRecord
  AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLRomNamesPins
  AguaLInstallSourceRows AguaLInstallationCount AguaLPendingDecode AguaLPendingReads
  AguaLPendingMarker AguaLPendingPhaseB AguaLPendingDriver AguaLPendingSomeFrame
  AguaLPendingOriginStep AguaLPendingOriginFold AguaLPendingOriginDriver.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingOriginRows.

(** The return marker toggles bit 63.  A matching marker at the actual
    return therefore fixes the word read from the final control array. *)
Local Lemma unmark n : marker (marker n) = n.
Proof.
  assert (Double : add (W halfModulus) (W halfModulus) = W 0).
  { apply U_injective. rewrite add_unsigned, !U_W. reflexivity. }
  unfold marker. rewrite <- add_assoc, Double, X64CompilerBin.add_comm, add_zero.
  reflexivity.
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke checkerAfterPreparation
  abiFuelM marker preparedDecls U W readWord.

(** A single prepared start is shared by the parser, reserved pins, physical
    declaration rows, pending queue, and the residual execution. *)
Definition FrontendZero input pins values final :=
  exists user, Parsed input user /\
    exists records k signal last start names levels lists graph persistent scratch
      handles nameHandles levelHandles raw declarations,
    AllFileInputLines (octets input) 0 records /\
    applyAllFileLines StateD_init records = inr user /\
    abiFuelM = Datatypes.S k /\ values = retVal signal /\ final = heap last /\
    Related declarations (preparedDecls user) /\
    TenSourceState names levels lists graph persistent scratch (heap start)
      handles nameHandles levelHandles raw /\
    ParamReady (heap start) /\ FullDeclarationArena levels (heap start) declarations /\
    SourceRows user levels (heap start) declarations /\
    readWord (heap start) (tier0 1) (W 1) = W 0 /\
    NamesPinned (heap start) (W 1) checkerReservedPrimaryNames /\
    AguaLPendingReads.records (heap start) =
      AguaLPendingReads.records (initialHeap checkerTable input pins) /\
    AguaLPendingDecode.pendCount (heap start) = 0%nat /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      checkerAfterPreparation (setLocs start [2%nat] [W 0]) = Ok (signal,last).

Lemma slots k s last user levels raw :
  SourceRows user levels (heap s) raw ->
  pendCount (heap s) = 0 ->
  Traversal k s last (List.length (preparedDecls user)) ->
  OrderedSlots (heap last) (List.length (preparedDecls user)).
Proof.
  intros Rows Zero (pins & pinned & acc & folded & packed & compacted &
    Intern & _ & _ & Order & _ & Compact & Last).
  pose proof (unchanged_call "intern_all_pins" _ _ _ _ _ eq_refl Intern) as [First _].
  pose proof (unchanged_call "par_compact" _ _ _ _ _ eq_refl Compact) as Kept.
  rewrite Last. apply (same_slots (heap folded)); [exact Kept|].
  apply (from_empty _ _ _ _ Order).
  - rewrite <- (proj1 Rows). exact (proj2 (U_range _)).
  - exact (eq_trans First Zero).
Qed.

Definition Addresses user levels start raw m count :=
  let len := List.length (preparedDecls user) in
  pendCount m = Z.to_nat (U count) /\ Z.to_nat (U count) <= len /\
  forall j, j < Z.to_nat (U count) ->
    exists i d g v, j <= i < len /\ i + Z.to_nat (U count) <= len + j /\
      nth_error (preparedDecls user) i = Some d /\ Row levels (heap start) raw i d /\
      U (W (Z.of_nat i)) = Z.of_nat i /\
      Origin m j i g v /\ Later m j i /\
      (forall final, PendingRun m count final -> Called m g v).

Definition OrderedChecks input m count :=
  exists user levels start raw k signal last,
    Parsed input user /\ SourceRows user levels (heap start) raw /\
    readWord (heap start) (tier0 1) (W 1) = W 0 /\
    abiFuelM = Datatypes.S k /\ [marker count] = retVal signal /\ m = heap last /\
    NamesPinned (heap start) (W 1) checkerReservedPrimaryNames /\
    pendCount (heap start) = 0 /\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      checkerAfterPreparation (setLocs start [2%nat] [W 0]) = Ok (signal,last) /\
    Reads k (setLocs start [2%nat] [W 0]) last user levels raw /\
    Addresses user levels start raw m count.

Lemma addresses user levels start raw m count :
  SourceRows user levels (heap start) raw ->
  ld64 m (tier0 1) (W 130) = Ok count ->
  OrderedSlots m (List.length (preparedDecls user)) ->
  Addresses user levels start raw m count.
Proof.
  intros Rows Header [Size All].
  assert (Count : pendCount m = Z.to_nat (U count)).
  { unfold pendCount. rewrite (AguaLFrontIdGet.front_id_ld64 _ _ _ _ Header). reflexivity. }
  split; [exact Count|]. split; [rewrite <- Count; exact Size|].
  intros j Inside. rewrite <- Count in Inside.
  destruct (All j Inside) as (i & g & v & Range & Room & Trace & Strict).
  destruct (nth_error (preparedDecls user) i) as [d|] eqn:At.
  - exists i,d,g,v. split; [exact Range|]. split; [rewrite <- Count; exact Room|].
    split; [exact At|]. split; [exact (proj1 (proj1 (proj2 Rows) i d) At)|].
    split.
    + apply word_constant_value. pose proof (proj1 Rows) as Bound.
      pose proof (U_range (fullDeclarationCount (heap start))). lia.
    + split; [exact Trace|]. split; [exact Strict|].
      intros final Run.
      destruct (pending_reads _ _ _ Run) as [_ [_ Calls]].
      exact (position_call _ _ _ _ _ (proj1 Trace) (Calls j ltac:(rewrite <- Count; exact Inside))).
  - apply nth_error_None in At. lia.
Qed.

Theorem from_prepared input pins m count :
  FrontendZero input pins [marker count] m -> OrderedChecks input m count.
Proof.
  intro Ready.
  destruct Ready
    as (user & Parse & lines & k & signal & last & start & names & levels & lists &
        graph & persistent & scratch & handles & nh & lh & raw & ds & _ & _ &
        Fuel & Word & Heap & _ & _ & _ & _ & Rows & Flag & Pinned & _ & Zero & Rest).
  pose proof (traversal k (setLocs start [2%nat] [W 0]) signal last
    (List.length (preparedDecls user)) (proj1 Rows) Rest) as Trace.
  pose proof (slots k (setLocs start [2%nat] [W 0]) last user levels ds Rows Zero Trace)
    as Ordered.
  exists user,levels,start,ds,k,signal,last.
  split; [exact Parse|]. split; [exact Rows|]. split; [exact Flag|]. split; [exact Fuel|].
  split; [exact Word|]. split; [exact Heap|]. split; [exact Pinned|].
  split; [exact Zero|]. split; [exact Rest|].
  split; [exact (source_reads user levels ds k (setLocs start [2%nat] [W 0]) last Rows Trace)|].
  destruct (proj2 (AguaLPendingMarker.tail _ _ _ _ Rest)) as (n & Header & ReturnedAt).
  rewrite ReturnedAt in Word. change ([marker count] = [marker n]) in Word.
  assert (Same : marker count = marker n) by exact (f_equal (List.hd (W 0)) Word).
  apply (f_equal marker) in Same. rewrite !unmark in Same. subst n.
  rewrite Heap. exact (addresses user levels start ds (heap last) count Rows Header Ordered).
Qed.

End AguaLPendingOriginRows.
Print Assumptions AguaLPendingOriginRows.from_prepared.
