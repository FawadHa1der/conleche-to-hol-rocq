(** The successful phase-A handoff already fixes the high pool's size.
    This is array zero on the high tier, distinct from the EREC region
    in array 136. Only three persistent live-row bounds remain in [LowRows]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap
  AguaLAbiBinaryValues AguaLDriverPhases AguaLArenaSchemas
  AguaLArenaLevelScratchInvariant AguaLPendingDriver AguaLPendingGraphState
  AguaLPendingVisits AguaLPendingScratchPool AguaLPendingWorkerPrefix
  AguaCheckerTable AguaCheckerSourceProgram AguaCheckerModeCode.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap
  AguaLAbiBinaryValues AguaLDriverPhases AguaLArenaSchemas
  AguaLArenaLevelScratchInvariant AguaLPendingDriver AguaLPendingGraphState
  AguaLPendingVisits AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLoaded.
Lemma size_high : abiSizeZ checkerTable (Tiered 0 true) = 4294967296.
Proof. vm_compute;reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram checkerTable W U abiFuelM abiWords abiSz Nat.pow invoke exec.
Lemma initial input pins :
  Upper (setGlobal (initialHeap checkerTable input pins) checkerMode (W 3)).
Proof.
  change (Z.of_nat (List.length (repeat (W 0) (abiSz checkerTable (Tiered 0 true)))) < 1099511627776).
  rewrite repeat_length, <- abi_size_binary, size_high. reflexivity.
Qed.
Theorem upper input pins m n : Handoff input pins m n -> Upper m.
Proof.
  intros [Phase _]. unfold phaseA,run in Phase.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram abiFuelM)
    "check_a" [W 0] (State (setGlobal (initialHeap checkerTable input pins) checkerMode (W 3))
      (localsInit []))) as [[vs t]|err] eqn:Run; cbn [bind] in Phase; [|discriminate].
  injection Phase as _ Heap. subst m.
  exact (AguaLPendingScratchPool.size _ _ _ _ _ _ Run (initial input pins)).
Qed.
Definition LowRows m := Low m CStr 1 2 /\ Low m CLevels 0 1 /\ Low m CLit 1 2.
Theorem ready input pins m n : Handoff input pins m n -> LowRows m -> Ready m.
Proof. intros Hand Rows. exact (conj (upper _ _ _ _ Hand) Rows). Qed.
Theorem visit x input pins m n last j pc v g k s t :
  Handoff input pins m n -> Observed x m -> Closed x ->
  (j = 0%nat \/ LowRows m) ->
  Visit m n last j pc v g k s t ->
  exists y, Observed y (heap s) /\ Grows x y /\ LevelScratchInvariant (lg y).
Proof.
  intros Hand Obs Off Bound Event.
  refine (AguaLPendingWorkerPrefix.first_or_ready _ _ _ _ _ _ _ _ _ _ _ Obs Off _ Event).
  destruct Bound as [Zero|Rows]; [now left|right;exact (ready _ _ _ _ Hand Rows)].
Qed.
End AguaLPendingWorkerLoaded.
Print Assumptions AguaLPendingWorkerLoaded.upper AguaLPendingWorkerLoaded.ready
  AguaLPendingWorkerLoaded.visit.
