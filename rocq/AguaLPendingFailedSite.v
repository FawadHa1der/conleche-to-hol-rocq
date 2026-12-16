(** At the first failed source check, the actual worker has its scratch
    tier open. Given the installation sites, local work at just this
    visit already suffices for a contradiction. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaCheckerSourceProgram
  AguaLPendingGraphState AguaLPendingPinResources AguaLPendingReady
  AguaLPendingRomFold AguaLPendingPromoteSites AguaLFrontStrPutPool AguaLPendingPinComplete AguaLPendingPinSites
  AguaLPendingGraphInstall AguaLPendingGraphTargets AguaLPendingSliceClosed
  AguaLPendingFailedVisit AguaLPendingWorkerPoolVisit AguaLPendingLocalCalls AguaLArenaLevelScratchInvariant.
From ConLeche Require Import Syntax CachedState CachedPending
  X64Words AguaL AguaLIwReset AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPreparedSourceRows AguaLPendingDriver AguaLPendingPhaseB
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingReady AguaLPendingRichQueue
  AguaLPendingVisits AguaLPendingLevelMemo AguaLPendingLqReset
  AguaLPendingReadbackGrowth AguaLPendingWorkerOrder AguaLPendingWorkerMatch
  AguaLPendingWorkerFailure AguaLPendingBoundCalls AguaLPendingFrontend AguaLPendingLinked.
Import ListNotations X64Words AguaL AguaLIwReset AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPreparedSourceRows AguaLPendingDriver AguaLPendingPhaseB
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingReady AguaLPendingRichQueue
  AguaLPendingVisits AguaLPendingLevelMemo AguaLPendingLqReset
  AguaLPendingReadbackGrowth AguaLPendingWorkerOrder AguaLPendingWorkerMatch.

Import ListNotations X64Words AguaL AguaLAbiLayout AguaLPendingGraphState
  AguaLPendingPinResources.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingFailedSite.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram exec invoke W U abiFuelM.

Definition Sites levels base len :=
  forall x fuel first pv pinned,
    lg x = levels -> Observed x base -> Closed x ->
    abiFuelM = Datatypes.S fuel -> heap first = base ->
    invoke P (exec P fuel) "intern_all_pins" [] first = Ok (pv,pinned) ->
    ld64 (heap pinned) (tier0 67) (W 0) = Ok (W (Z.of_nat len)) ->
    Resources (heap pinned) ->
    forall y, Observed y (heap pinned) -> Closed y -> Grows x y ->
      AguaLPendingPromoteSites.Required y 0 len (W 0) (heap pinned).

Theorem sufficient levels base len :
  Sites levels base len -> AguaLPendingPinComplete.Sites levels base len.
Proof.
  intros Calls x fuel first pv pinned At Obs Off Depth Start Run Count Room y Live Shut Grow.
  exact (AguaLPendingRomFold.steps _ _ _ _ _ Room
    (AguaLPendingPromoteSites.required _ _ _ _ _
      (AguaLFrontStrPutPool.pool_ok_small _ (proj1 Room))
      (Calls x fuel first pv pinned At Obs Off Depth Start Run Count Room y Live Shut Grow))).
Qed.

Local Opaque preparedDecls physicalLevelView pinned queueOf.
Theorem local_failure input pins m count last user levels base entries mode fe error :
  Prepared input user levels base m count ->
  Resources base ->
  physicalLevelView base (pinned base) = Some NodeZero ->
  Sites levels base (List.length (preparedDecls user)) ->
  AguaLPendingFailedVisit.Failed input pins m count last user levels base entries mode fe error ->
  exists j pc entry reason v g k s t f later,
    AguaLPendingWorkerFailure.First mode fe entries j entry reason /\
    error = CachedPending.CheckFailure reason (CachedPending.position entry) /\
    j < Z.to_nat (U count) /\
    nth_error (queueOf m (Z.to_nat (U count))) j = Some pc /\
    at_position (preparedDecls user) pc entry /\
    RowsAt levels base (preparedDecls user) pc /\
    Visit m count last j pc v g k s t /\
    AguaLPendingWorkerOrder.Ordered k v g (vg pc) (heap s) (heap t) f /\
    Extends levels base later (heap s) /\
    AguaLArenaLevelScratchInvariant.LevelScratchInvariant later /\
    levelScratchOpen later = true /\
    ~ AguaLPendingLocalCalls.Required mode fe entry (vg pc) k v levels base (heap s) (heap t) f.
Proof.
  intros Ready Pool Pin Rules
    (j & pc & entry & reason & v & g & k & s & t & f & First & Err & Size & Found &
      Pos & Rows & Event & Flow & Hand & Missing).
  pose proof (AguaLPendingPinComplete.sufficient _ _ _
    (AguaLPendingPinComplete.ready _ _ _ _ _ _ Ready)
    (sufficient _ _ _ Rules)) as AtPins.
  pose proof (AguaLPendingGraphInstall.installed _ _ _ _ _ _ Ready Pool
    (AguaLPendingGraphTargets.sufficient _ _ _
      (AguaLPendingPinSites.sufficient _ _ _ AtPins))) as Installed.
  destruct (AguaLPendingGraphTargets.entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ Installed Hand
    (or_intror (AguaLPendingSliceClosed.remaining _ _ _)) Event)
    as (later & Growth & Invariant & Flag).
  exists j,pc,entry,reason,v,g,k,s,t,f,later.
  split; [exact First|]. split; [exact Err|]. split; [exact Size|]. split; [exact Found|].
  split; [exact Pos|]. split; [exact Rows|]. split; [exact Event|]. split; [exact Flow|].
  split; [exact Growth|]. split; [exact Invariant|]. split; [exact Flag|].
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _
    (AguaLPendingSliceClosed.ready _ _ _ _ Hand) Event Flow) as [Reset Mid].
  intro Support. exact (Missing later Growth
    (AguaLPendingLocalCalls.simulation _ _ _ _ _ _ _ _ _ _ _ Pin Reset Mid Support)).
Qed.
End AguaLPendingFailedSite.
