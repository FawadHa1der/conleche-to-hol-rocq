(** Use the actual cleared memo when the inline bound is saturated.
    The free-variable predicate follows from parsing. The two remaining
    table traversals use their own physical entry states. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare SourceCheckerSplit CachedIndexedValues
  BlockInstall SourceIndex CachedState
  CachedCoreCalls CachedExecutable CachedPending X64Words AguaL AguaLEnvRec
  AguaLHoistFrame AguaLAllocationFrame AguaLIwReset AguaLPreparedSourceRows
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingRichQueue
  AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingVisits
  AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLPendingGuardReachable AguaLPendingGuardWrites AguaLPendingGuardGraphs
  AguaCheckerSourceProgram AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPendingGuardIntegration AguaLPendingLqEntry AguaLPendingLqTheorem
  AguaLPendingWorkerOrder AguaLHoistUniverseFrame AguaLHoistExprFrame
  AguaLPendingGuardFrame BlockPositivity SourceFrame CachedGuards
  AguaLPendingBvarCalls AguaLPendingGuardCalls AguaLPendingGuardFvars AguaLPendingWorkerGate.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLHoistFrame AguaLAllocationFrame
  AguaLIwReset AguaLPreparedSourceRows AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls
  AguaLPendingVisits AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLPendingGuardReachable AguaLPendingGuardWrites
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPendingGuardIntegration AguaLPendingWorkerOrder.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardBounds.

Local Opaque AguaCheckerSourceProgram W U add run exec invoke
  iwResetMemory decVG CachedExecutable.core preparedDecls.


Definition Bound n e m t expr :=
  forall k fields,
    n = Datatypes.S k ->
    run AguaCheckerSourceProgram k "der_bv" [e] m = Ok (fields,m) ->
    ((head_word fields = W 0 -> t = m -> BlockPositivity.bvarBound expr = 0) /\
     (head_word fields = W 32767 -> forall j, k = Datatypes.S j ->
       AguaLPendingBvarCalls.Walk j e m t -> BlockPositivity.bvarBound expr = 0)).

Lemma loose n e m t expr :
  AguaLPendingGuardCalls.Loose n e m t -> Bound n e m t expr ->
  looseBVarsBounded 0 expr = true.
Proof.
  intros Calls Fields.
  destruct (AguaLPendingBvarCalls.trace _ _ _ _ Calls)
    as (k & values & Fuel & Read & Branch).
  apply (proj2 (SourceFrame.bounded_spec expr 0)).
  destruct (Fields _ _ Fuel Read) as [Small Large].
  destruct Branch as [[Zero Same]|[Sat [j [Depth Body]]]].
  - rewrite (Small Zero Same). exact (Nat.le_refl _).
  - rewrite (Large Sat j Depth Body). exact (Nat.le_refl _).
Qed.

Definition Traversals fe entry group k v f u :=
  forall cmp off len loaded bounded tested validated later,
    AguaLPendingLevelMemo.Trace k (level f) (pinned (normalized f)) (normalized f) cmp ->
    HoistFrame (normalized f) cmp -> AllocationFrame cmp loaded ->
    Chain group v (depth f) off len loaded bounded tested validated (guarded f) ->
    Start entry group later loaded off len ->
    Start entry group later bounded off len ->
    Start entry group later tested off len ->
    Start entry group later validated off len ->
    Start entry group later (guarded f) off len -> Frame loaded (guarded f) ->
    UniverseCompare.isEquiv u Syntax.LZero = Some true ->
    Bound (depth f) (value_word group) loaded bounded (body_expr entry) /\
    (AguaLPendingGuardCalls.Params (depth f) off len (value_word group) tested validated ->
      allLevelParamsDefined (cv_lparams (header entry)) (body_expr entry) = true) /\
    (AguaLPendingGuardCalls.Constants (depth f) v (value_word group) validated (guarded f) ->
      CachedGuards.constsResolveFP (view fe entry) (body_expr entry) = true).

Theorem checks input user levels base m count pc entry fe k v f u :
  AguaLPendingReady.Prepared input user levels base m count ->
  at_position (preparedDecls user) pc entry ->
  Traversals fe entry (vg pc) k v f u ->
  AguaLPendingWorkerGate.Checks fe entry (vg pc) k v f u.
Proof.
  intros Prep Pos Rules cmp off len loaded bounded tested validated later
    Memo Before Space Steps Loaded Bounded Tested Validated Final Writes Equal.
  destruct (Rules cmp off len loaded bounded tested validated later
    Memo Before Space Steps Loaded Bounded Tested Validated Final Writes Equal)
    as (Field & Params & Consts).
  destruct Steps as (Loose & _ & Level & Resolve).
  exact (AguaLPendingGuardFvars.predicates _ _ _ _ _ _ _ _ _ Prep Pos
    (loose _ _ _ _ _ Loose Field) (Params Level) (Consts Resolve)).
Qed.
End AguaLPendingGuardBounds.
Print Assumptions AguaLPendingGuardBounds.loose AguaLPendingGuardBounds.checks.
