(** Specialize the theorem guard to the one normalized sort from
    this worker. Derive physical stage readbacks, comparison truth,
    and slot preservation before asking for the traversal predicates.
    Other group kinds bypass the entire guard with the same heap. *)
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
  AguaLPendingGuardFrame.
Import ListNotations X64Words AguaL AguaLEnvRec AguaLHoistFrame AguaLAllocationFrame
  AguaLIwReset AguaLPreparedSourceRows AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingWorker AguaLPendingValueCalls AguaLPendingCoreCalls
  AguaLPendingVisits AguaLPendingReadbackGrowth AguaLPendingReady AguaLPendingLevelMemo
  AguaLPendingGuardReachable AguaLPendingGuardWrites
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLPendingGuardIntegration AguaLPendingWorkerOrder.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerGate.

Local Opaque AguaCheckerSourceProgram W U add run exec invoke
  iwResetMemory decVG CachedExecutable.core preparedDecls.


Definition Checks fe entry group k v f u :=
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
    Predicates fe entry.

Definition ReadyAt levels base entry group m s :=
  Inv (AguaLPendingLqEntry.Relation levels base) PhysicalExpr entry group m s.

Lemma theorem_pass levels base fe entry group k v g f s u :
  physicalLevelView base (pinned base) = Some NodeZero ->
  Row levels base group entry ->
  k = Datatypes.S (inner f) ->
  Live g group (normalized f) ->
  ReadyAt levels base entry group (normalized f) s ->
  PhysicalLevel (normalized f) (level f) u ->
  Guards k v g (value_word group) (level f) (normalized f) (guarded f) ->
  Checks fe entry group k v f u ->
  CachedIndexedValues.theoremGuards (view fe entry) (header entry) (body_expr entry) u =
    BlockInstallation.ret tt /\ ReadyAt levels base entry group (guarded f) s.
Proof.
  intros Pin Origin Budget Decode Before Level Calls Rules.
  pose proof (proj1 Before) as Cache.
  destruct Cache as (_ & later & _ & (Growth & _) & _).
  destruct (AguaLPendingReadbackGrowth.observed _ _ _ _ Growth)
    as (names & lists & graph & State & Lists & Graph).
  destruct (row_frame _ _ _ _ _ _ Growth Origin) as
    (h & e & Read & ParamsAt & TypeAt & ValueAt).
  destruct (AguaLPendingGuardFrame.parameters _ _ _ _ _ _ _ _ _ _ _ _ _
    Decode State Lists Graph Read Calls) as
    (n & cmp & off & len & loaded & bounded & tested & validated &
     Fuel & Trace & Compare & Alloc & Count & NamesAt & Shared & RowAt & Rest).
  unfold inner in Budget. rewrite Budget in Fuel. injection Fuel as Index. subst n.
  pose proof (AguaLHoistFrame.trans _ _ _ Compare (allocation_hoist _ _ Alloc)) as Both.
  assert (Initial : Start entry group later loaded off len).
  { split.
    - exists names,lists,graph. split; [exact Shared|].
      split; [exact (AguaLHoistUniverseFrame.observed _ _ _ Both Lists)|
              exact (AguaLHoistExprFrame.observed _ _ _ Both Graph)].
    - split.
      + exists h,e. exact (conj RowAt (conj ParamsAt (conj TypeAt ValueAt))).
      + rewrite ParamsAt. exact (conj Count NamesAt). }
  destruct (AguaLPendingGuardGraphs.staged entry group v (depth f) off len
    loaded bounded tested validated (guarded f) later Initial Rest)
    as (Bound & Free & Params & Last & F).
  destruct (AguaLPendingLqTheorem.preserved _ _ _ _ _ _ _ _ _ _
    (proj1 Before) Pin Level Trace Compare Alloc F) as [Yes Final].
  destruct (Rules cmp off len loaded bounded tested validated later Trace Compare Alloc Rest
    Initial Bound Free Params Last F Yes) as (Bounded & NoFvar & Defined & Resolved).
  split.
  - unfold CachedIndexedValues.theoremGuards, CachedIndexedValues.valueGuards.
    rewrite Yes, Bounded, NoFvar, Defined, Resolved. reflexivity.
  - exact (conj Final (physical _ _ _ _ (proj1 Last) (proj1 (proj2 Last)))).
Qed.

Definition Passed fe entry u :=
  SourceCheckerSplit.kind (CachedPending.group entry) = SourceCheckerSplit.TheoremValue ->
  CachedIndexedValues.theoremGuards (view fe entry) (header entry) (body_expr entry) u =
    BlockInstallation.ret tt.

Theorem pass levels base fe ds pc entry k v g f s u :
  physicalLevelView base (pinned base) = Some NodeZero ->
  RowsAt levels base ds pc -> at_position ds pc entry ->
  k = Datatypes.S (inner f) ->
  Live g (vg pc) (normalized f) ->
  ReadyAt levels base entry (vg pc) (normalized f) s ->
  PhysicalLevel (normalized f) (level f) u ->
  AguaLPendingWorkerOrder.guard k v g (vg pc) f ->
  (vgKind (vg pc) = Thm -> Checks fe entry (vg pc) k v f u) ->
  Passed fe entry u /\ ReadyAt levels base entry (vg pc) (guarded f) s.
Proof.
  intros Pin Rows Position Budget Decode Before Level Branch Rules.
  assert (Kind : SourceCheckerSplit.kind (CachedPending.group entry) =
    rich_kind (vgKind (vg pc))).
  { destruct Position as (d & group & _ & _ & Match & ->). exact Match. }
  unfold Passed. rewrite Kind. unfold AguaLPendingWorkerOrder.guard in Branch.
  destruct (vgKind (vg pc)) eqn:VK;
    try rewrite VK in Branch; cbn [theorem_kind] in Branch; cbn [rich_kind].
  - rewrite Branch. split; [discriminate|exact Before].
  - assert (Needed : Checks fe entry (vg pc) k v f u).
    { apply Rules. first [exact VK | reflexivity]. }
    destruct (theorem_pass _ _ _ _ _ _ _ _ _ _ _ Pin
      (AguaLPendingGuardReachable.source _ _ _ _ _ Rows Position VK)
      Budget Decode Before Level Branch Needed) as [Pass EndState].
    split; [intro; exact Pass|exact EndState].
  - rewrite Branch. split; [discriminate|exact Before].
Qed.
End AguaLPendingWorkerGate.
Print Assumptions
  AguaLPendingWorkerGate.theorem_pass
  AguaLPendingWorkerGate.pass.
