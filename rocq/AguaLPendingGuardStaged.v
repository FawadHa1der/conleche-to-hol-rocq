(** Specialize the staged guard interface using the actual two-key
    memo. The level comparison obligations are replaced by provenance
    at entry and one physical zero pin at preparation. A hit already
    preserves provenance. A miss isolates the post-write table, with
    no further table changes during the four traversals. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaLPendingInvariantFrames
  Syntax LevelCompare X64Words AguaL CachedState
  AguaLArenaNameLevelInvariant AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLHoistFrame AguaLAllocationFrame AguaLPendingWorker
  AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingReadbackGrowth
  AguaLPendingGuardReachable AguaLPendingGuardIntegration AguaLPendingGuardWrites
  AguaLPendingGuardGraphs
  AguaLPendingLevelMemo AguaLPendingGuardOrigin AguaLPendingGuardEpoch.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLHoistFrame
  AguaLAllocationFrame AguaLPendingWorker AguaLPendingValueCalls
  AguaLPendingCoreCalls AguaLPendingReadbackGrowth AguaLPendingGuardReachable
  AguaLPendingGuardIntegration AguaLPendingGuardWrites AguaLPendingLevelMemo
  AguaLPendingGuardOrigin AguaLPendingGuardEpoch.
Unset Implicit Arguments.
Module AguaLPendingGuardStaged.

Local Opaque U W levelView physicalLevelView pinned UniverseCompare.isEquiv.

Definition PreparedAt levels base m later names :=
  Extends levels base later m /\ NameLevelInvariant names later m /\
  pinned m = pinned base /\ Entries m names later (pinned m).

Definition Writes k x m compared names later :=
  forall n, k = Datatypes.S n -> Compared n x (pinned m) m compared ->
    Entries compared names later (pinned compared).

Lemma after_compare k x m compared names later :
  Entries m names later (pinned m) ->
  AguaLPendingLevelMemo.Trace k x (pinned m) m compared ->
  Writes k x m compared names later ->
  Entries compared names later (pinned compared).
Proof.
  intros Before (n & slot & steps & Fuel & [Hit|Miss]) Update.
  - destruct Hit as (_ & _ & ->). exact Before.
  - exact (Update n Fuel (proj2 Miss)).
Qed.

Definition Staged R fe entry group k v g levels base :=
  forall m s x u next,
    Inv (Tracked R g group) PhysicalExpr entry group m s -> PhysicalLevel m x u ->
    Guards k v g (value_word group) x m next ->
    exists current names,
      PreparedAt levels base m current names /\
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
        Origin names current x (pinned m) ->
        pinned next = pinned base ->
        NameLevelInvariant names current next ->
        (Writes k x m compared names current -> Entries next names current (pinned next)) ->
        Predicates fe entry /\ R next s.

Theorem theorem_case R fe entry group k v g levels base :
  physicalLevelView base (pinned base) = Some NodeZero ->
  Staged R fe entry group k v g levels base ->
  TheoremCase R fe entry group k v g levels base.
Proof.
  intros Pin Sim m s x u next Before Read Calls.
  destruct (Sim _ _ _ _ _ Before Read Calls) as
    (current & names & (Growth & State & Same & Valid) & Stage).
  split; [exists current; exact Growth|].
  intros n compared off len loaded bounded checkedHeap validated later
    Fuel Trace Compare Alloc Run Initial Bound Free Params EndState F.
  pose proof (pin_retained _ _ _ _ Growth Pin Same) as Zero.
  pose proof (cache names current m k x u compared State Read Zero Valid) as Memo.
  split; [exact Memo|].
  apply (Stage _ _ _ _ _ _ _ _ _ Fuel Trace Compare Alloc Run Initial
    Bound Free Params EndState F).
  - exact (AguaLPendingGuardReachable.equivalence _ _ _ _ _ Trace Memo).
  - exact (known _ _ _ _ _ _ _ State Read Zero Valid Trace).
  - exact (eq_trans (pin_guard _ _ _ _ _ _ _ Calls) Same).
  - exact (AguaLPendingGuardGraphs.shared _ _ _ _ F
      (AguaLPendingInvariantFrames.hoist _ _ _ _
        (AguaLHoistFrame.trans _ _ _ Compare (allocation_hoist _ _ Alloc)) State)).
  - intro WritesAt. exact (entries _ _ _ _ _ Alloc F
      (after_compare _ _ _ _ _ _ Valid Trace WritesAt)).
Qed.
End AguaLPendingGuardStaged.
Print Assumptions
  AguaLPendingGuardStaged.after_compare
  AguaLPendingGuardStaged.theorem_case.
