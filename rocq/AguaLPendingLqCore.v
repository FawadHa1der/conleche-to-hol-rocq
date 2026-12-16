(** The antecedents on all four simulations are restricted to the
    same initialized refinement. Its history is populated by real paired
    runs. The EREC row, input syntax and stamped memo at every return
    follow from root extension and the four concrete miss sites. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare BlockInstall SourceIndex CachedState CachedLevels
  CachedCoreCalls CachedExecutable CachedPending X64Words AguaL AguaLEnvRec
  AguaLHoistFrame AguaLAllocationFrame AguaLIwReset AguaLPreparedSourceRows
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingRichQueue
  AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingVisits
  AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLPendingGuardReachable AguaLPendingGuardWrites AguaLPendingGuardGraphs
  AguaCheckerSourceProgram AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLPendingGuardIntegration AguaLPendingLqReset AguaLPendingLqEntry AguaLPendingLqTheorem
  AguaLPendingLqBoundary AguaLPendingLqSites AguaLPendingLqWorker
  AguaLPendingGuardOrigin AguaLPendingLqDomain.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLHoistFrame AguaLAllocationFrame
  AguaLIwReset AguaLPreparedSourceRows AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls
  AguaLPendingVisits AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLPendingGuardReachable AguaLPendingGuardWrites
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPendingGuardIntegration AguaLPendingLqDomain.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqCore.

Local Opaque AguaCheckerSourceProgram W U add run exec invoke
  iwResetMemory decVG CachedExecutable.core preparedDecls.

Definition Calls Q mode fe entry k v g group levels base initial :=
  let R := Refine Q mode fe entry k v g group levels base initial in
  let r := CachedExecutable.core mode (view fe entry) in
  let Rel := Inv (Tracked R g group) PhysicalExpr entry group in
  (forall n m s w e replies next,
     k = Datatypes.S n -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "infer" [W 0;v;W 0;w] m = Ok (replies,next) ->
     exists ty t, CachedCoreCalls.infer r 0 e s = BlockInstallation.ret (ty,t) /\
       CachedLevels.Valid t /\ Q next t /\ PhysicalExpr next (head_word replies) ty /\
       AguaLPendingLqBoundary.Effects "infer" n [W 0;v;W 0;w] m base levels next) /\
  (forall n m s w e replies next,
     k = Datatypes.S (Datatypes.S n) -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "whnf" [W 0;v;W 0;w] m = Ok (replies,next) ->
     exists ty t, CachedCoreCalls.whnf r 0 e s = BlockInstallation.ret (ty,t) /\
       CachedLevels.Valid t /\ Q next t /\ PhysicalExpr next (head_word replies) ty /\
       AguaLPendingLqBoundary.Effects "whnf" n [W 0;v;W 0;w] m base levels next) /\
  (vgKind group = Thm -> Checks Q mode fe entry k v g group levels base initial) /\
  (forall n m s w e replies next,
     k = Datatypes.S n -> Rel m s -> PhysicalExpr m w e ->
     run AguaCheckerSourceProgram n "defeq" [W 0;v;W 0;w;type_word group] m =
       Ok (replies,next) -> head_word replies <> W 0 ->
     exists t, CachedCoreCalls.defeq r 0 e (cv_type (header entry)) s =
       BlockInstallation.ret (true,t)).



Theorem link Q mode fe entry k v g levels base initial ds pc :
  physicalLevelView base (pinned base) = Some NodeZero ->
  RowsAt levels base ds pc -> at_position ds pc entry ->
  Calls Q mode fe entry k v g (vg pc) levels base initial ->
  Simulations (Refine Q mode fe entry k v g (vg pc) levels base initial)
    mode fe entry k v g (vg pc) levels base.
Proof.
  intros Pin Rows Position (InferAt & WhnfAt & GuardAt & Equal).
  split.
  - intros n m s w e replies next Fuel Before Read Run.
    destruct (InferAt _ _ _ _ _ _ _ Fuel Before Read Run)
      as (ty & t & Pure & Valid & QAfter & Output & Effects).
    destruct (proj1 (proj1 Before)) as (Input & _ & Path).
    destruct (AguaLPendingLqBoundary.worker "infer" n _ _ _ _ _ _ _ _ _ _ _
      (proj1 AguaLPendingLqSites.roots) eq_refl Rows Position
      Input Pin Effects Valid Run) as [Final Words].
    exists ty,t. split; [exact Pure|]. split; [|exact Output].
    split; [|exact Words]. split; [exact Final|]. split; [exact QAfter|].
    exact (AguaLPendingLqDomain.Infer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Path Fuel Read Run Pure Output).
  - split.
    + intros n m s w e replies next Fuel Before Read Run.
      destruct (WhnfAt _ _ _ _ _ _ _ Fuel Before Read Run)
        as (ty & t & Pure & Valid & QAfter & Output & Effects).
      destruct (proj1 (proj1 Before)) as (Input & _ & Path).
      destruct (AguaLPendingLqBoundary.worker "whnf" n _ _ _ _ _ _ _ _ _ _ _
        (proj1 (proj2 AguaLPendingLqSites.roots)) eq_refl Rows Position
        Input Pin Effects Valid Run) as [Final Words].
      exists ty,t. split; [exact Pure|]. split; [|exact Output].
      split; [|exact Words]. split; [exact Final|]. split; [exact QAfter|].
      exact (AguaLPendingLqDomain.Whnf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Path Fuel Read Run Pure Output).
    + split; [|exact Equal]. intro Kind.
      exact (AguaLPendingLqDomain.theorem_case _ _ _ _ _ _ _ _ _ _ _
        Pin (GuardAt Kind)).
Qed.

Definition Obligations input m count last user levels base entries mode fe :=
  forall j pc entry v g k s t,
    j < Z.to_nat (U count) ->
    nth_error (queueOf m (Z.to_nat (U count))) j = Some pc ->
    nth_error entries j = Some entry ->
    at_position (preparedDecls user) pc entry ->
    Prepared input user levels base m count ->
    RowsAt levels base (preparedDecls user) pc ->
    Visit m count last j pc v g k s t ->
    let initial := iwResetMemory (heap s) in
    exists later, exists Q : mem -> CachedState.CState -> Prop,
      Extends levels base later (heap s) /\
      AguaLPendingLqReset.Cold initial /\ Q initial CachedState.empty /\
      Calls Q mode fe entry k v g (vg pc) levels base initial.

Theorem remaining input m count last user levels base entries mode fe :
  physicalLevelView base (pinned base) = Some NodeZero ->
  Obligations input m count last user levels base entries mode fe ->
  AguaLPendingReady.Remaining input m count last user levels base entries mode fe.
Proof.
  intros Pin Facts. apply AguaLPendingGuardIntegration.remaining.
  intros j pc entry v g k s t Inside Here There Position Ready Rows Event.
  destruct (Facts _ _ _ _ _ _ _ _ Inside Here There Position Ready Rows Event)
    as (later & Q & Growth & Cold & Start & Rules).
  exists later,(Refine Q mode fe entry k v g (vg pc) levels base (iwResetMemory (heap s))).
  split; [exact Growth|]. split.
  - intros _. split.
    + exact (AguaLPendingLqWorker.initialized _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Ready Event Growth Cold).
    + split; [exact Start|constructor].
  - exact (link _ _ _ _ _ _ _ _ _ _ _ _ Pin Rows Position Rules).
Qed.
End AguaLPendingLqCore.
Print Assumptions
  AguaLPendingLqCore.link
  AguaLPendingLqCore.remaining.
