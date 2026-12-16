(** The worker proof needs only its actual two infer arguments, the
    whnf of the first result and the accepting defeq on the second.
    Start at the exact empty logical state. Each subsequent logical
    state occurs only as the output of the preceding pure computation.
    No memo preservation is required after the second infer or defeq. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax CachedBinderInference BlockInstall SourceIndex
  CachedState CachedLevels
  CachedCoreCalls CachedExecutable CachedPending X64Words AguaL AguaLEnvRec
  AguaLIwReset AguaLPreparedSourceRows
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingRichQueue
  AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingVisits
  AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaCheckerSourceProgram AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPendingGuardIntegration AguaLPendingLqEntry
  AguaLPendingLqBoundary AguaLPendingLqSites AguaLPendingLqWorker
  AguaLPendingWorkerOrder
  AguaLPendingDriver AguaLPendingWorkerGate AguaLPendingStampVisit.
Import ListNotations X64Words AguaL AguaLEnvRec
  AguaLIwReset AguaLPreparedSourceRows AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls
  AguaLPendingVisits AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPendingGuardIntegration AguaLPendingWorkerOrder AguaLPendingWorkerGate.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerMatch.

Local Opaque AguaCheckerSourceProgram W U add run exec invoke
  iwResetMemory decVG CachedExecutable.core preparedDecls.


Definition Correspondence mode fe entry group k v levels base m t f :=
  let r := CachedExecutable.core mode (view fe entry) in
  let Rel := ReadyAt levels base entry group in
  let ready := iwResetMemory m in
  Rel ready CachedState.empty ->
  run AguaCheckerSourceProgram (inner f) "infer" [W 0;v;W 0;type_word group]
    ready = Ok (types f,inferred f) ->
  exists expected s1,
    CachedCoreCalls.infer r 0 (cv_type (header entry)) CachedState.empty =
      BlockInstallation.ret (expected,s1) /\
    CachedLevels.Valid s1 /\
    PhysicalExpr (inferred f) (head_word (types f)) expected /\
    AguaLPendingLqBoundary.Effects "infer" (inner f)
      [W 0;v;W 0;type_word group] ready base levels (inferred f) /\
    (Rel (inferred f) s1 ->
     run AguaCheckerSourceProgram (depth f) "whnf" [W 0;v;W 0;head_word (types f)]
       (inferred f) = Ok (sorts f,normalized f) ->
     exists result s2,
       CachedCoreCalls.whnf r 0 expected s1 = BlockInstallation.ret (result,s2) /\
       CachedLevels.Valid s2 /\
       PhysicalExpr (normalized f) (head_word (sorts f)) result /\
       AguaLPendingLqBoundary.Effects "whnf" (depth f)
         [W 0;v;W 0;head_word (types f)] (inferred f) base levels (normalized f) /\
       (Rel (normalized f) s2 ->
        forall u, result = ESort u -> PhysicalLevel (normalized f) (level f) u ->
          (vgKind group = Thm -> AguaLPendingWorkerGate.Checks fe entry group k v f u) /\
          (Passed fe entry u -> Rel (guarded f) s2 ->
            run AguaCheckerSourceProgram (inner f) "infer" [W 0;v;W 0;value_word group]
              (guarded f) = Ok (bodies f,compared f) ->
            exists actual s3,
              CachedCoreCalls.infer r 0 (body_expr entry) s2 = BlockInstallation.ret (actual,s3) /\
              PhysicalExpr (compared f) (head_word (bodies f)) actual /\
              (run AguaCheckerSourceProgram (inner f) "defeq"
                [W 0;v;W 0;head_word (bodies f);type_word group]
                (compared f) = Ok (answers f,t) -> head_word (answers f) <> W 0 ->
                exists s4, CachedCoreCalls.defeq r 0 actual (cv_type (header entry)) s3 =
                  BlockInstallation.ret (true,s4))))).

Theorem fresh mode fe entry ds pc k v g levels base m t f :
  physicalLevelView base (pinned base) = Some NodeZero ->
  RowsAt levels base ds pc -> at_position ds pc entry ->
  AguaLPendingWorkerOrder.Ordered k v g (vg pc) m t f ->
  Live g (vg pc) (iwResetMemory m) ->
  ReadyAt levels base entry (vg pc) (iwResetMemory m) CachedState.empty ->
  Correspondence mode fe entry (vg pc) k v levels base m t f ->
  CachedPending.fresh mode fe entry = inr tt.
Proof.
  intros Pin Rows Position (Budget & _ & _ & _ & First & Whnf & IsSort & _ & Guard & BodyCall & CompareCall & Nonzero)
    Decode Initial Rules.
  destruct (Rules Initial First) as (expected & s1 & TypeAt & Valid1 & Read & Effects1 & Normalize).
  pose proof (AguaLPendingLqBoundary.worker "infer" (inner f) _ _ _ _ _ _ _ _ _ _ _
    (proj1 AguaLPendingLqSites.roots) eq_refl Rows Position
    (proj1 Initial) Pin Effects1 Valid1 First) as Mid.
  destruct (Normalize Mid Whnf) as (result & s2 & Normal & Valid2 & Sort & Effects2 & Branch).
  pose proof (AguaLPendingLqBoundary.worker "whnf" (depth f) _ _ _ _ _ _ _ _ _ _ _
    (proj1 (proj2 AguaLPendingLqSites.roots)) eq_refl Rows Position
    (proj1 Mid) Pin Effects2 Valid2 Whnf) as After.
  destruct (physical_sort _ _ _ Sort IsSort) as (u & Shape & Level).
  destruct (Branch After u Shape Level) as [Checks Tail].
  assert (LiveAt : Live g (vg pc) (normalized f)).
  { unfold Live. rewrite (pool_run _ "whnf" _ _ _ _ eq_refl Whnf),
      (pool_run _ "infer" _ _ _ _ eq_refl First). exact Decode. }
  destruct (AguaLPendingWorkerGate.pass _ _ _ _ _ _ _ _ _ _ _ _
    Pin Rows Position Budget LiveAt After Level Guard Checks) as [PassedAt Guarded].
  destruct (Tail PassedAt Guarded BodyCall) as (actual & s3 & Body & Actual & Compare).
  destruct (Compare CompareCall Nonzero) as [s4 Equal].
  refine (AguaLPendingWorker.worker mode fe entry expected u actual s1 s2 s3 s4
    TypeAt _ PassedAt Body Equal).
  unfold CachedBinderInference.ensureSortI, CachedState.bindC. rewrite Normal,Shape. reflexivity.
Qed.

Theorem visit input pins user mode fe levels base m count last j pc entry v g k s t later f :
  physicalLevelView base (pinned base) = Some NodeZero ->
  AguaLPendingDriver.Handoff input pins m count -> j < Z.to_nat (U count) ->
  Prepared input user levels base m count ->
  RowsAt levels base (preparedDecls user) pc -> at_position (preparedDecls user) pc entry ->
  Visit m count last j pc v g k s t ->
  AguaLPendingWorkerOrder.Ordered k v g (vg pc) (heap s) (heap t) f ->
  Extends levels base later (heap s) ->
  Correspondence mode fe entry (vg pc) k v levels base (heap s) (heap t) f ->
  CachedPending.fresh mode fe entry = inr tt.
Proof.
  intros Pin Hand Inside Ready Rows Position Event Flow Growth Rules.
  pose proof (AguaLPendingStampVisit.visit _ _ _ _ _ _ _ _ _ _ _ _ Hand Inside Event) as Cold.
  refine (fresh _ _ _ _ _ _ _ _ _ _ _ _ _ Pin Rows Position Flow
    (AguaLPendingGuardIntegration.initial _ _ _ _ _ _ _ _ _ _ Event) _ Rules).
  exact (AguaLPendingReady.start _ _ _ _ _ _ _ _ Rows Position Growth
    (AguaLPendingLqWorker.initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Ready Event Growth Cold)).
Qed.
End AguaLPendingWorkerMatch.
Print Assumptions
  AguaLPendingWorkerMatch.fresh
  AguaLPendingWorkerMatch.visit.
