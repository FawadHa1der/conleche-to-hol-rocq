(** Carry exact source queue selection through the prepared worker
    reduction. The position and group results do not depend on any
    worker simulation. Equality of the full records needs visibility
    as well. The last implication makes the missing hypotheses explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax SourceIndex CachedInstallDriver CachedPending
  X64Words AguaLFrontAllFileFast AguaLPreparedSourceRows
  AguaLPendingDriver AguaLPendingPhaseB AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingFrontend AguaLPendingLinked AguaLPendingRichQueue AguaLPendingReady
  AguaLPendingSourceOrder AguaLPendingExactQueue AguaLPendingGuardIntegration.
Import ListNotations X64Words AguaLFrontAllFileFast AguaLPreparedSourceRows
  AguaLPendingDriver AguaLPendingPhaseB AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingSourceOrder AguaLPendingExactQueue CachedInstallDriver.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerSelection.

Local Opaque preparedDecls U W install queueOf CachedPending.walk.

Definition Selection input pins m count last :=
  let queue := queueOf m (Z.to_nat (U count)) in
  Handoff input pins m count /\ PendingRun m count last /\ PendR m queue /\
  exists user levels base entries,
    Parsed input user /\ AguaLPendingReady.Prepared input user levels base m count /\
    aligned (preparedDecls user) queue entries /\
    map CachedPending.position entries = indices 0 (preparedDecls user) /\
    forall immediate p, install immediate (preparedDecls user) initial = inr p ->
      map key entries = map key (pendingChecks p) /\
      (entries = pendingChecks p <-> Forall (ViewAt immediate (preparedDecls user)) queue) /\
      (forall mode, Forall (ViewAt immediate (preparedDecls user)) queue ->
        AguaLPendingGuardIntegration.Remaining input m count last user levels base entries
          mode (environment p) ->
        checkDecls immediate mode (preparedDecls user) = inr (SourceIndex.environment (environment p))).

Theorem selected input pins m count last :
  Z.of_nat (List.length input) < halfModulus ->
  Handoff input pins m count -> PendingRun m count last ->
  Selection input pins m count last.
Proof.
  intros Small Hand Run.
  pose proof (AguaLPendingFrontend.handoff_zero _ _ _ _ Small Hand) as Zero.
  destruct (AguaLPendingLinked.handoff _ _ _ _
    (AguaLPendingFrontend.ordered_handoff _ _ _ _ Small Hand) Hand) as (_ & _ & Related & _).
  destruct (AguaLPendingReady.reduce _ _ _ _ _ Zero Hand Run)
    as (user & levels & base & entries & Parse & Ready & Align & Worker).
  destruct (exact_selection _ _ _ _ _ _ _ _ Ready Related Align) as [Positions All].
  unfold Selection. cbv zeta.
  split; [exact Hand|]. split; [exact Run|]. split; [exact Related|].
  exists user,levels,base,entries. split; [exact Parse|]. split; [exact Ready|].
  split; [exact Align|]. split; [exact Positions|]. intros immediate p Install.
  destruct (All _ _ Install) as [Keys Same].
  split; [exact Keys|]. split; [exact Same|]. intros mode Views Sim.
  pose proof (Worker mode (environment p)
    (AguaLPendingGuardIntegration.remaining _ _ _ _ _ _ _ _ _ _ Sim)) as Walk.
  unfold checkDecls. rewrite Install, <- (proj2 Same Views), Walk. reflexivity.
Qed.

Theorem completed input pins :
  Z.of_nat (List.length input) < halfModulus ->
  (CompletedPending input pins <-> exists m count last, Selection input pins m count last).
Proof.
  intro Small. split.
  - intros (m & count & last & Hand & Run). exists m,count,last.
    exact (selected _ _ _ _ _ Small Hand Run).
  - intros (m & count & last & Hand & Run & _).
    exists m,count,last. exact (conj Hand Run).
Qed.

End AguaLPendingWorkerSelection.
Print Assumptions AguaLPendingWorkerSelection.selected AguaLPendingWorkerSelection.completed.
