(** The four traversal predicates are the only remaining guard
    conclusions for this relation. The input graph, positive comparison
    semantics, unchanged pure cache and final physical slot invariant
    are derived from worker state and actual calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaLPendingInvariantFrames
  Syntax LevelCompare BlockInstall CachedState CachedPending
  CachedIndexedValues X64Words AguaL AguaLArenaNameLevelInvariant
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLHoistFrame
  AguaLAllocationFrame AguaLPendingWorker AguaLPendingValueCalls
  AguaLPendingCoreCalls AguaLPendingReadbackGrowth AguaLPendingLevelMemo
  AguaLPendingGuardOrigin AguaLPendingGuardEpoch AguaLPendingGuardReachable
  AguaLPendingGuardIntegration AguaLPendingGuardGraphs AguaLPendingGuardWrites
  AguaLPendingGuardStaged AguaLPendingLqFrame AguaLPendingLqPositive
  AguaLPendingLqEntry AguaLPendingLqTransfer.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLHoistFrame
  AguaLAllocationFrame AguaLPendingWorker AguaLPendingValueCalls
  AguaLPendingCoreCalls AguaLPendingReadbackGrowth AguaLPendingLevelMemo
  AguaLPendingGuardOrigin AguaLPendingGuardEpoch AguaLPendingGuardReachable
  AguaLPendingGuardIntegration AguaLPendingGuardWrites
  AguaLPendingGuardStaged AguaLPendingLqEntry.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqTheorem.

Local Opaque pinned physicalLevelView UniverseCompare.isEquiv.

Lemma traversals levels base later m t :
  Extends levels base later m -> Frame m t ->
  Extends levels base later t.
Proof.
  intros (old & names & lists & more & graph & target & State & Now &
    Lists & More & Expressions & Graph & Grow) F.
  exists old,names,lists,more,graph,target.
  exact (conj State (conj (AguaLPendingGuardGraphs.shared _ _ _ _ F Now)
    (conj Lists (conj (AguaLPendingGuardGraphs.lists _ _ _ F More)
    (conj Expressions (conj (AguaLPendingGuardGraphs.expressions _ _ _ F Graph) Grow)))))).
Qed.

Lemma preserved levels base m s k x u compared loaded next :
  Relation levels base m s ->
  physicalLevelView base (pinned base) = Some NodeZero ->
  PhysicalLevel m x u ->
  AguaLPendingLevelMemo.Trace k x (pinned m) m compared ->
  HoistFrame m compared -> AllocationFrame compared loaded -> Frame loaded next ->
  UniverseCompare.isEquiv u Syntax.LZero = Some true /\ Relation levels base next s.
Proof.
  intros (Cache & later & names & (Growth & State & Same & _) & Slots)
    Pin Read Trace Compare Alloc F.
  destruct (AguaLPendingLqPositive.trace _ _ _ _ _ _ _ Slots State Read
    (pin_retained _ _ _ _ Growth Pin Same) Trace) as (Yes & After & Keep).
  pose proof (AguaLHoistFrame.trans _ _ _ Compare (allocation_hoist _ _ Alloc)) as Both.
  destruct (AguaLPendingGuardEpoch.unchanged _ _ _ Alloc F) as (_ & _ & Final).
  split; [exact Yes|].
  apply (AguaLPendingLqTransfer.rebuild levels base later names next s Cache
    (traversals _ _ _ _ _ (AguaLPendingLqTransfer.hoist _ _ _ _ _ Growth Both) F)
    (AguaLPendingGuardGraphs.shared _ _ _ _ F
      (AguaLPendingInvariantFrames.hoist _ _ _ _ Both State)) (eq_trans Final (eq_trans Keep Same))).
  rewrite Final. exact (AguaLPendingLqFrame.framed _ _ _ _ _
    (AguaLPendingLqFrame.suffix _ _ _ Alloc F) After).
Qed.

Definition BooleanChecks fe entry group k v g levels base :=
  forall m s x u next,
    Inv (Tracked (Relation levels base) g group) PhysicalExpr entry group m s ->
    PhysicalLevel m x u -> Guards k v g (value_word group) x m next ->
    forall n compared off len loaded bounded checkedHeap validated later,
      k = Datatypes.S (Datatypes.S n) ->
      AguaLPendingLevelMemo.Trace k x (pinned m) m compared ->
      HoistFrame m compared -> AllocationFrame compared loaded ->
      Chain group v n off len loaded bounded checkedHeap validated next ->
      Start entry group later loaded off len ->
      Start entry group later bounded off len ->
      Start entry group later checkedHeap off len ->
      Start entry group later validated off len ->
      Start entry group later next off len -> Frame loaded next ->
      UniverseCompare.isEquiv u Syntax.LZero = Some true ->
      Predicates fe entry.

Theorem theorem_case fe entry group k v g levels base :
  physicalLevelView base (pinned base) = Some NodeZero ->
  BooleanChecks fe entry group k v g levels base ->
  TheoremCase (Relation levels base) fe entry group k v g levels base.
Proof.
  intros Pin Checks m s x u next Before Read Calls.
  pose proof (proj1 (proj1 Before)) as Input.
  destruct Input as (_ & current & names & (Growth & State & Same & Entries) & _).
  split; [exists current; exact Growth|].
  intros n compared off len loaded bounded checkedHeap validated later
    Fuel Trace Compare Alloc Run Initial Bound Free Params EndState F.
  destruct (preserved _ _ _ _ _ _ _ _ _ _ (proj1 (proj1 Before))
    Pin Read Trace Compare Alloc F) as [Yes Final].
  split.
  - exact (AguaLPendingGuardOrigin.cache names current m k x u compared State Read
      (pin_retained _ _ _ _ Growth Pin Same) Entries).
  - split; [|exact Final].
    exact (Checks m s x u next Before Read Calls n compared off len loaded bounded
      checkedHeap validated later Fuel Trace Compare Alloc Run Initial Bound Free Params
      EndState F Yes).
Qed.
End AguaLPendingLqTheorem.
Print Assumptions
  AguaLPendingLqTheorem.traversals
  AguaLPendingLqTheorem.preserved
  AguaLPendingLqTheorem.theorem_case.
