(** Preparation reaches an empty pending queue.  The parser, declaration
    rows, pending control word and residual program refer to one execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax Frontend ExportFastDriver SourcePreludeParse
  SourcePreparation SourcePreparationUtf8Prefix SourceHoistDecodedIndex
  X64Words AguaL AguaLModeDispatch AguaLAbiLayout AguaLAbiInitialHeap
  AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord
  AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLRomNamesPins
  AguaLFrontAllFileFast AguaLFrontFullDeclarationArena AguaLPreparedSourceRows
  AguaLFrontUtf8State AguaLFrontPreludePrefix AguaLInvokeCallerFrame AguaLPresizeFrame
  AguaCheckerReservedNameValues AguaCheckerTable AguaCheckerSourceProgram
  AguaCheckerModeCode AguaCheckerCallExecution AguaCheckerCompleteDriverExecution
  AguaCheckerPresizePrefix AguaCheckerEntryFrontendCalls AguaCheckerEntryAfterFrontend
  AguaCheckerEntryAcceptedInput AguaCheckerLoadedFrontendPrepareResources
  AguaCheckerPrepareCompletePins AguaLDriverSource AguaLDriverPhases
  AguaLDriverPreparedPins AguaLPendingOriginRows AguaLPendingMarker AguaLPendingDriver
  AguaLPendingOriginDriver AguaLPendingReads AguaLPendingDecode.
Import ListNotations X64Words AguaL AguaLModeDispatch AguaLAbiLayout
  AguaLAbiInitialHeap AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord
  AguaLArenaMemory AguaLFrontTenSourceState AguaLFrontParamPutRoom AguaLRomNamesPins
  AguaLFrontAllFileFast AguaLFrontFullDeclarationArena AguaLPreparedSourceRows
  AguaLFrontUtf8State AguaLFrontPreludePrefix AguaLInvokeCallerFrame AguaLPresizeFrame
  SourceHoistDecodedIndex AguaLDriverSource AguaLDriverPhases AguaLDriverPreparedPins
  AguaLPendingMarker AguaLPendingDriver AguaLPendingOriginDriver.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingFrontend.

Local Opaque AguaCheckerSourceProgram run exec invoke checkerTable checkerArenaTail
  checkerAfterFrontend checkerAfterPreparation SourcePreludeParse.state abiFuelM
  checkerDriverFirst checkerDriverSecond U W.

Definition FrontendZero := AguaLPendingOriginRows.FrontendZero.

Theorem prepared_frontend_zero input pins vs m :
  Z.of_nat (List.length input) < halfModulus ->
  phaseA input pins = Ok (vs,m) ->
  hd (W 0) vs <> W 1 ->
  PreparedFirst input pins [hd (W 0) vs] m /\ FrontendZero input pins vs m.
Proof.
  intros Small Phase Active.
  assert (First : checkerDriverFirst input pins = Ok ([hd (W 0) vs],m)).
  { rewrite first_dispatch, Phase. reflexivity. }
  split; [exact (driver_first_prepared _ _ _ _ Small First Active)|].
  assert (Size : Z.of_nat (List.length input) + 4 < wordModulus).
  { unfold halfModulus in Small. unfold wordModulus. lia. }
  assert (Accepted : vs <> [W 1]).
  { intro Reject. apply Active. rewrite Reject. reflexivity. }
  unfold phaseA in Phase.
  destruct (checker_entry_accepted_input input pins checkerMode (W 3) abiFuelM
    [W 0] vs m Accepted Size Phase) as [records Lines].
  rewrite initial_octets in Lines.
  destruct (checker_arena_entry input pins checkerMode (W 3) abiFuelM [W 0] vs m Phase)
    as (Caps & PinPrefix & k & signal & last & next & Fuel & Values & Final & Heap &
        Frame & Empty & ArenaTail).
  destruct (checker_entry_frontend_calls k next signal last ArenaTail)
    as (pinValues & pinned & preludeValues & prelude & frontValues & front & PinRun &
        PreludeRun & FrontRun & Rest).
  pose proof (invoke_caller_frame AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "builtin_prelude" [] (setLocs pinned [2%nat] pinValues) pinned preludeValues prelude
    eq_refl PreludeRun) as PreludeCall.
  pose proof (invoke_caller_frame AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "front_run" [] (setLocs prelude [2%nat] preludeValues) (State (heap prelude) (locals pinned))
    frontValues front eq_refl FrontRun) as UserCall.
  pose proof (presized input pins checkerMode (W 3) (heap next) Frame) as Start.
  pose proof (kept "intern_reserved_pins" _ _ _ _ _ input pins eq_refl PinRun Start) as PinOK.
  pose proof (kept "builtin_prelude" _ _ _ _ _ input pins eq_refl PreludeRun PinOK) as PreOK.
  pose proof (kept "front_run" _ _ _ _ _ input pins eq_refl FrontRun PreOK) as FrontOK.
  destruct (checker_loaded_frontend_prepare_resources input pins checkerMode (W 3) records
    k k k next pinValues pinned preludeValues (State (heap prelude) (locals pinned))
    frontValues (State (heap front) (locals pinned)) Caps Heap PinPrefix Size Lines
    PinRun PreludeCall UserCall)
    as (PinValues & PreludeValues & FrontValues & names & levels & lists & graph &
        persistent & scratch & handles & nameHandles & levelHandles & raw & user &
        Fold & Utf8 & SourceState & Params & Arena & Flag & Marker & NameMemo &
        SeenMemo & Seen & Pins).
  subst frontValues.
  assert (SignalAccepted : retVal signal <> [W 1]) by (rewrite <- Values; exact Accepted).
  destruct (checker_after_frontend_success k (setLocs front [1%nat] [W 0])
    signal last SignalAccepted Rest)
    as (FrontZero & preparedValues & prepared & Prepare & Tail).
  destruct (kept "prepare_prelude" _ _ _ _ _ input pins eq_refl Prepare FrontOK)
    as [Array Zero].
  pose proof (utf8_decls _ _ Utf8) as Decoded.
  change (Related (st_decls raw) (st_decls SourcePreludeParse.state ++ st_decls user))
    in Decoded.
  destruct (SourcePreparationUtf8Prefix.prepare_rows (st_decls raw)
    (st_decls SourcePreludeParse.state) (st_decls user) Decoded)
    as (prefix & suffix & Rows & Length & Decode).
  assert (Count : U (readWord (heap front) (tier0 1) (W 240)) = Z.of_nat (List.length prefix)).
  { rewrite Marker, Length.
    change (U (W 11) = Z.of_nat (List.length SourcePreludeParse.declarations)).
    rewrite SourcePreludeParse.eleven_declarations, U_W. vm_compute. reflexivity. }
  destruct (checker_prepare_complete_pins names levels lists graph persistent scratch handles
    nameHandles levelHandles raw prefix suffix (fun _ => None) (fun _ => None) [] k
    (setLocs front [1%nat] [W 0]) preparedValues prepared SourceState Params
    ltac:(rewrite <- Rows; exact Arena) Flag Count NameMemo SeenMemo Seen Pins Prepare)
    as (PreparedValues & Locals & names' & Views & PreparedState & PreparedParams &
        PreparedArena & PreparedFlag & PreparedPins).
  subst preparedValues.
  exists user. split.
  - assert (Fit : Z.of_nat (List.length input) < wordModulus) by lia.
    exact (fast _ _ _ Fit Lines Fold).
  - exists records,k,signal,last,prepared,names',levels,lists,graph,persistent,scratch,
      handles,nameHandles,levelHandles,raw,(SourcePreparation.prepare prefix suffix).
    split; [exact Lines|]. split; [exact Fold|]. split; [exact Fuel|].
    split; [exact Values|]. split; [exact Final|]. split; [exact Decode|].
    split; [exact PreparedState|]. split; [exact PreparedParams|]. split; [exact PreparedArena|].
    split; [exact (source_rows user levels (heap prepared) _ Decode PreparedArena)|].
    exact (conj PreparedFlag (conj PreparedPins (conj Array (conj Zero Tail)))).
Qed.

Local Opaque phaseA marker.

Corollary handoff_zero input pins m count :
  Z.of_nat (List.length input) < halfModulus ->
  Handoff input pins m count -> FrontendZero input pins [marker count] m.
Proof.
  intros Size [First [_ [_ Small]]].
  assert (Marked : hd (W 0) [marker count] <> W 1).
  { cbn [hd]. intro Word.
    pose proof (proj1 (marker_spec _ Small)) as High. rewrite Word in High.
    assert (One : U (W 1) = 1) by (rewrite U_W, Z.mod_small; unfold wordModulus; lia).
    pose proof (U_range count). unfold halfModulus in *. lia. }
  exact (proj2 (prepared_frontend_zero _ _ _ _ Size First Marked)).
Qed.

Theorem ordered_handoff input pins m count :
  Z.of_nat (List.length input) < halfModulus ->
  Handoff input pins m count -> AguaLPendingOriginRows.OrderedChecks input m count.
Proof.
  intros Small Hand.
  exact (AguaLPendingOriginRows.from_prepared input pins m count
    (handoff_zero _ _ _ _ Small Hand)).
Qed.

End AguaLPendingFrontend.
Print Assumptions
  AguaLPendingFrontend.prepared_frontend_zero
  AguaLPendingFrontend.handoff_zero
  AguaLPendingFrontend.ordered_handoff.
