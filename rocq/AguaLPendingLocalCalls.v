(** Apply the worker graph and memo facts at the actual infer and whnf
    sites. Parsed input supplies the free-variable check. *)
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
  AguaLPendingDriver AguaLPendingWorkerGate AguaLPendingStampVisit AguaLPendingWorkerMatch
  AguaLPendingGuardBounds AguaLPendingGraphWalk AguaLPendingBoundCalls
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphEffects
  AguaLPendingWorkerInterns AguaLPendingWorkerPoolEntry AguaLPendingWorkerPoolVisit
  AguaLPendingWorkerPoolAccess AguaLPendingWorkerPoolPayload AguaLPendingSliceClosed.
Import ListNotations X64Words AguaL AguaLEnvRec
  AguaLIwReset AguaLPreparedSourceRows AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls
  AguaLPendingVisits AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPendingGuardIntegration AguaLPendingWorkerOrder AguaLPendingWorkerGate.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLocalCalls.

Local Opaque AguaCheckerSourceProgram W U add run exec invoke
  iwResetMemory decVG CachedExecutable.core preparedDecls.


(** Scratch payloads are read at the actual pool call. Persistent
    slices and empty scratch strings follow from the ordered prefix. *)
Definition Effects root fuel args initial base :=
  AguaLPendingWorkerInterns.Children root fuel args initial /\
  AguaLPendingWorkerPoolPayload.Bounds root fuel args initial /\
  AguaLPendingWorkerPoolPayload.Arithmetic root fuel args initial /\
  AguaLPendingWorkerGraphEffects.Misses root fuel args initial base.

Lemma effects root fuel args initial base :
  AguaLPendingWorkerPoolEntry.node root ->
  AguaLPendingWorkerPoolEntry.Entry initial ->
  Effects root fuel args initial base ->
  AguaLPendingWorkerGraphEffects.Required root fuel args initial base.
Proof.
  intros Node AtCall (Child & Fits & Math & Memo).
  exact (AguaLPendingWorkerPoolPayload.required _ _ _ _ _ Node AtCall Child Fits Math Memo).
Qed.

Definition Required mode fe entry group k v levels base m t f :=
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
    Effects "infer" (inner f)
      [W 0;v;W 0;type_word group] ready base /\
    (Rel (inferred f) s1 ->
     run AguaCheckerSourceProgram (depth f) "whnf" [W 0;v;W 0;head_word (types f)]
       (inferred f) = Ok (sorts f,normalized f) ->
     exists result s2,
       CachedCoreCalls.whnf r 0 expected s1 = BlockInstallation.ret (result,s2) /\
       CachedLevels.Valid s2 /\
       PhysicalExpr (normalized f) (head_word (sorts f)) result /\
       Effects "whnf" (depth f)
         [W 0;v;W 0;head_word (types f)] (inferred f) base /\
       (Rel (normalized f) s2 ->
        forall u, result = ESort u -> PhysicalLevel (normalized f) (level f) u ->
          (vgKind group = Thm -> AguaLPendingGuardBounds.Traversals fe entry group k v f u) /\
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

Theorem simulation mode fe entry group k v levels base m t f :
  physicalLevelView base (pinned base) = Some NodeZero ->
  AguaLPendingWorkerPoolEntry.Entry (iwResetMemory m) ->
  AguaLPendingWorkerPoolEntry.Entry (inferred f) ->
  Required mode fe entry group k v levels base m t f ->
  AguaLPendingBoundCalls.Simulation mode fe entry group k v levels base m t f.
Proof.
  intros Pin Reset MidPool Support Initial First.
  destruct (Support Initial First)
    as (expected & s1 & Infer & Valid & Read & Facts & Tail).
  exists expected,s1. split; [exact Infer|]. split; [exact Valid|]. split; [exact Read|].
  split.
  - exact (AguaLPendingWorkerGraphEffects.effects _ _ _ _ _ _ _ levels
      (proj1 AguaLPendingWorkerGraphCode.roots) Pin
      (effects _ _ _ _ _ (proj1 AguaLPendingWorkerPoolEntry.roots) Reset Facts) First).
  - intros Mid Whnf.
    destruct (Tail Mid Whnf)
      as (result & s2 & Norm & Valid2 & Read2 & Facts2 & More).
    exists result,s2. split; [exact Norm|]. split; [exact Valid2|]. split; [exact Read2|].
    split; [|exact More].
    exact (AguaLPendingWorkerGraphEffects.effects _ _ _ _ _ _ _ levels
      (proj2 AguaLPendingWorkerGraphCode.roots) Pin
      (effects _ _ _ _ _ (proj2 AguaLPendingWorkerPoolEntry.roots) MidPool Facts2) Whnf).
Qed.

Definition Calls input m count last user levels base entries mode fe :=
  forall j pc entry v g k s t f,
    j < Z.to_nat (U count) ->
    nth_error (queueOf m (Z.to_nat (U count))) j = Some pc ->
    nth_error entries j = Some entry ->
    at_position (preparedDecls user) pc entry ->
    Prepared input user levels base m count ->
    RowsAt levels base (preparedDecls user) pc ->
    Visit m count last j pc v g k s t ->
    AguaLPendingWorkerOrder.Ordered k v g (vg pc) (heap s) (heap t) f ->
    Required mode fe entry (vg pc) k v levels base (heap s) (heap t) f.

Theorem calls input pins m count last user levels base entries mode fe :
  AguaLPendingDriver.Handoff input pins m count ->
  physicalLevelView base (pinned base) = Some NodeZero ->
  Calls input m count last user levels base entries mode fe ->
  AguaLPendingGraphWalk.Calls input m count last user levels base entries mode fe.
Proof.
  intros Hand Pin Work j pc entry v g k s t f Size Found Queued Pos Prep Rows Visited Flow.
  destruct (AguaLPendingWorkerPoolVisit.both _ _ _ _ _ _ _ _ _ _ _
    (AguaLPendingSliceClosed.ready _ _ _ _ Hand) Visited Flow) as [Reset Mid].
  exact (AguaLPendingBoundCalls.matched _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prep Pos
    (simulation _ _ _ _ _ _ _ _ _ _ _ Pin Reset Mid
      (Work j pc entry v g k s t f Size Found Queued Pos Prep Rows Visited Flow))).
Qed.
End AguaLPendingLocalCalls.
