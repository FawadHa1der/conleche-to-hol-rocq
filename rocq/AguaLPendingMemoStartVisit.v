(** The real zero-filled loader supplies the initial strict bound
    on all slot stamps. Preserve it through phase A, any completed
    pending items, scratch_enter, and the worker's IW reset. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingMemoSortHits AguaLPendingMemoSortRows AguaLPendingMemoSortFrame
  AguaCheckerSourceProgram
  AguaLAbiInitialHeap AguaLAbiLayout AguaLDriverPhases AguaLArenaSlots AguaLPresizeLoaded
  AguaLPendingDriver AguaLPendingPhaseB AguaLPendingRange AguaLPendingVisits
  AguaLIwReset AguaLIwResetGraph AguaCheckerModeCode AguaCheckerTable
  AguaLPendingMemoStartBounds AguaLPendingMemoStartOutside.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLProtectedArray AguaLProtectedControlCell
  AguaLAbiInitialHeap AguaLAbiLayout AguaLDriverPhases AguaLArenaSlots AguaLPresizeLoaded
  AguaLPendingDriver AguaLPendingPhaseB AguaLPendingRange AguaLPendingVisits
  AguaLIwReset AguaLPendingMemoStartBounds AguaLPendingMemoStartOutside.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoStartVisit.
Local Notation P := AguaCheckerSourceProgram.
Local Notation S := AguaLPendingMemoSortHits.schema.

Lemma separate : W 200 <> W 56.
Proof. intro Eq. apply (f_equal U) in Eq. discriminate. Qed.
Local Opaque AguaCheckerSourceProgram checkerTable abiFuelM exec invoke W U add sub mul iwResetMemory.

Lemma initial table input pins mode value :
  Stale (setGlobal (initialHeap table input pins) mode value).
Proof.
  set (m := setGlobal (initialHeap table input pins) mode value).
  assert (Zero : forall a i, readWord m (tier0 a) i = W 0).
  { intros a i. unfold m,initialHeap,readWord. apply load_heap_zero. }
  assert (Stamp : memoStamp S m = W 1).
  { unfold memoStamp. rewrite Zero. exact zero_add_one. }
  intro j. unfold AguaLPendingMemoSortRows.cell. rewrite Zero,Stamp,zero_unsigned,one_unsigned. lia.
Qed.
Lemma phase input pins values m :
  phaseA input pins = Ok (values,m) -> Stale m.
Proof.
  intro Phase. unfold phaseA,run in Phase.
  destruct (invoke P (exec P abiFuelM) "check_a" [W 0]
    (State (setGlobal (initialHeap checkerTable input pins) checkerMode (W 3)) (localsInit [])))
    as [[vs t]|err] eqn:CallRun;cbn [bind] in Phase;[|discriminate].
  injection Phase as _ Heap. subst m.
  exact (stale "check_a" _ _ _ _ _ eq_refl CallRun
    (initial checkerTable input pins checkerMode (W 3))).
Qed.
Lemma seeded m count : Stale m -> Stale (heap (pendingState m count)).
Proof.
  refine (retained m (heap (pendingState m count)) _).
  unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0));split;reflexivity.
Qed.
Lemma prefix tag lo hi initial final :
  Ordered tag lo hi initial final -> Stale initial -> Stale final.
Proof.
  intro Order. induction Order as [index m|
    index limit initial fuel start returned middle final Before Small Heap Item Tail IH].
  - exact (fun C => C).
  - intro C. apply IH. rewrite <- Heap in C.
    exact (stale "check_pending" _ _ _ _ _ eq_refl Item C).
Qed.
Theorem visit input pins m count last j pc v g k s t :
  Handoff input pins m count -> Visit m count last j pc v g k s t ->
  AguaLPendingMemoSortRows.Table (iwResetMemory (heap s)).
Proof.
  intros [Phase _] (tag & start & middle & evs & entered & dvs & dropped &
    _ & Prefix & _ & Enter & _ & _ & Place & _).
  pose proof (seeded m count (phase _ _ _ _ Phase)) as Seed.
  pose proof (prefix _ _ _ _ _ Prefix Seed) as Previous.
  pose proof (stale "scratch_enter" _ _ _ _ _ eq_refl Enter Previous) as Before.
  rewrite Place. change (AguaLPendingMemoSortRows.Table (iwResetMemory (heap entered))).
  apply AguaLPendingMemoSortRows.fresh.
  refine (retained (heap entered) (iwResetMemory (heap entered)) _ Before). split.
  - apply AguaLIwResetGraph.arrays. discriminate.
  - apply AguaLIwResetGraph.controls. exact separate.
Qed.
End AguaLPendingMemoStartVisit.
