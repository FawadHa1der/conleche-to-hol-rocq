(** Retain the source computations, their order and all heap relations
    when discharging the parsed free-variable part of theorem checks. *)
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
  AguaLPendingGuardBounds AguaLPendingGraphWalk.
Import ListNotations X64Words AguaL AguaLEnvRec
  AguaLIwReset AguaLPreparedSourceRows AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls
  AguaLPendingVisits AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPendingGuardIntegration AguaLPendingWorkerOrder AguaLPendingWorkerGate.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingBoundCalls.

Local Opaque AguaCheckerSourceProgram W U add run exec invoke
  iwResetMemory decVG CachedExecutable.core preparedDecls.


Definition Simulation mode fe entry group k v levels base m t f :=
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

Lemma matched input user levels base m count pc entry mode fe k v before t f :
  Prepared input user levels base m count ->
  at_position (preparedDecls user) pc entry ->
  Simulation mode fe entry (vg pc) k v levels base before t f ->
  AguaLPendingWorkerMatch.Correspondence mode fe entry (vg pc) k v levels base before t f.
Proof.
  intros Prep Pos Sim Initial Infer.
  destruct (Sim Initial Infer) as (expected & s1 & TypeAt & Valid & Physical & First & Next).
  exists expected,s1. split; [exact TypeAt|]. split; [exact Valid|].
  split; [exact Physical|]. split; [exact First|].
  intros Ready Normalize.
  destruct (Next Ready Normalize) as (result & s2 & Whnf & Valid2 & Sort & Second & Test).
  exists result,s2. split; [exact Whnf|]. split; [exact Valid2|].
  split; [exact Sort|]. split; [exact Second|].
  intros Again u IsSort Level.
  destruct (Test Again u IsSort Level) as [Steps Tail].
  split; [|exact Tail]. intro ThmAt.
  exact (AguaLPendingGuardBounds.checks _ _ _ _ _ _ _ _ _ _ _ _ _ Prep Pos (Steps ThmAt)).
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
    Simulation mode fe entry (vg pc) k v levels base (heap s) (heap t) f.

Theorem calls input m count last user levels base entries mode fe :
  Calls input m count last user levels base entries mode fe ->
  AguaLPendingGraphWalk.Calls input m count last user levels base entries mode fe.
Proof.
  intros Work j pc entry v g k s t f Size Found Queued Pos Prep Rows Visited Flow.
  exact (matched _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prep Pos
    (Work j pc entry v g k s t f Size Found Queued Pos Prep Rows Visited Flow)).
Qed.
End AguaLPendingBoundCalls.
Print Assumptions AguaLPendingBoundCalls.matched AguaLPendingBoundCalls.calls.
