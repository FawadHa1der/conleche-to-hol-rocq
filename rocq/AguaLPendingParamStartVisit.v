(** An ordered prefix of real check_pending calls preserves
    the pending input's low parameter and name records. The
    immediately following scratch_enter excludes the high rows. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaCheckerSourceProgram
  AguaLIwReset AguaLIwResetGraph AguaLPendingVisits AguaLPendingParamFlow
  AguaLPendingRange AguaLPendingItem AguaLPendingPhaseB AguaLPendingPoolHistory
  AguaLPendingPersistentFrame AguaLPendingGraphBoundary AguaLPendingHighVisit
  AguaLPendingParamStartChain.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame
  AguaLIwReset AguaLPendingVisits AguaLPendingRange AguaLPendingItem
  AguaLPendingPhaseB AguaLPendingParamStartChain.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingParamStartVisit.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram exec invoke W U iwResetMemory.
Lemma enter k s vs t : invoke P (exec P k) "scratch_enter" [] s = Ok (vs,t) ->
  Good (heap s) -> Good (heap t).
Proof.
  intro Run. destruct (AguaLPendingGraphBoundary.entry _ _ _ _ Run) as [_ Keep].
  exact (frame _ _ (AguaLPendingPoolHistory.compose _ _ _
    (AguaLPendingPoolHistory.reset _ _) (AguaLPendingPoolHistory.framed _ _ Keep))).
Qed.
Lemma drop k s vs t : invoke P (exec P k) "scratch_drop" [] s = Ok (vs,t) ->
  Good (heap s) -> Good (heap t).
Proof.
  intro Run. destruct (AguaLPendingGraphBoundary.dropped _ _ _ _ Run) as (m & Keep & _ & Last).
  rewrite Last. exact (frame _ _ (AguaLPendingPoolHistory.compose _ _ _
    (AguaLPendingPoolHistory.framed _ _ Keep) (AguaLPendingPoolHistory.reset _ _))).
Qed.
Lemma ordered tag lo hi initial final : Ordered tag lo hi initial final ->
  Good initial -> Good final.
Proof.
  intro Order. induction Order as [i m|
    i limit initial fuel start returned middle final Before Small Heap Item Tail IH].
  - trivial.
  - intro Valid. rewrite <- Heap in Valid.
    destruct (item_exact _ _ _ _ _ _ Item) as
      (_ & _ & k & _ & _ & evs & entered & g & v & cvs & t & dvs & dropped &
        Enter & _ & _ & Check & Drop & Last).
    pose proof (proj1 (AguaLPendingGraphBoundary.enter _ _ _ _ Enter)) as Flag.
    pose proof (AguaLPendingPersistentFrame.worker k v g
      (setLoc (setLoc (setLocs entered [4%nat] evs) 2 g) 3 v) cvs t Flag Check) as Keep.
    apply IH. rewrite Last.
    exact (drop _ _ _ _ Drop (frame _ _ (AguaLPendingPoolHistory.active _ _ Keep)
      (enter _ _ _ _ Enter Valid))).
Qed.
Lemma pending m n : Good m -> Good (heap (pendingState m n)).
Proof.
  apply (frame m).
  unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)); split.
  all: intro c; destruct c; intros; reflexivity.
Qed.
Lemma iw m : Good m -> Good (iwResetMemory m).
Proof.
  apply (frame m). split.
  - intro c. exact (read_frame_count _ _ _
      (AguaLIwResetGraph.constructor_reads c m) (W 0) eq_refl).
  - intros c i j. exact (read_framed_field _ _ _ _ _ _
      (AguaLIwResetGraph.constructor_reads c m)).
Qed.
Theorem visit m count last j pc v g k s t :
  Good m -> Visit m count last j pc v g k s t ->
  AguaLPendingParamFlow.Table (iwResetMemory (heap s)).
Proof.
  intros Valid (tag & start & middle & evs & entered & dvs & dropped &
    _ & Prefix & _ & Enter & _ & _ & Place & _).
  pose proof (ordered _ _ _ _ _ Prefix (pending _ _ Valid)) as Prior.
  pose proof (enter _ _ _ _ Enter Prior) as Now. rewrite Place.
  change (AguaLPendingParamFlow.Table (iwResetMemory (heap entered))).
  exact (table _ (AguaLPendingHighVisit.empty _ _ _ _ Enter CParam) (iw _ Now)).
Qed.
End AguaLPendingParamStartVisit.
