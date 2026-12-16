(** At an arbitrary cached level comparison the worker relation needs
    input readback only when installing a new positive answer at the
    distinguished pin. A successful positive comparison with a readable
    argument also gives the corresponding result of CachedLevels. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaLPendingInvariantFrames
  Syntax LevelCompare BlockInstall CachedState CachedLevels
  X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaLevelGraph
  AguaLArenaLevelPhysicalNodes AguaLArenaMemoFindFunction
  AguaLHoistFrame AguaLHoistUniverseFrame AguaLHoistExprFrame
  AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingReadbackGrowth
  AguaLPendingLevelMemo AguaLPendingGuardOrigin AguaLPendingGuardEpoch
  AguaLPendingGuardFrame AguaLPendingGuardStaged AguaLPendingLqSlots
  AguaLPendingLqArbitrary AguaLPendingLqPositive AguaLPendingLqEntry
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaLevelGraph
  AguaLArenaLevelPhysicalNodes AguaLArenaMemoFindFunction AguaLHoistFrame
  AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingReadbackGrowth
  AguaLPendingLevelMemo AguaLPendingGuardOrigin AguaLPendingGuardEpoch
  AguaLPendingGuardStaged AguaLPendingLqEntry.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqTransfer.

Local Opaque AguaCheckerSourceProgram run W U add pinned physicalLevelView
  UniverseCompare.isEquiv CachedLevels.isEquivLM.

Lemma hoist levels base later m t :
  Extends levels base later m -> HoistFrame m t ->
  Extends levels base later t.
Proof.
  intros (old & names & lists & more & graph & target & State & Now &
    Lists & More & Expressions & Graph & Grow) Frame.
  exists old,names,lists,more,graph,target.
  exact (conj State (conj (AguaLPendingInvariantFrames.hoist _ _ _ _ Frame Now)
    (conj Lists (conj (AguaLHoistUniverseFrame.observed _ _ _ Frame More)
    (conj Expressions (conj (AguaLHoistExprFrame.observed _ _ _ Frame Graph) Grow)))))).
Qed.

Lemma rebuild levels base later names m s :
  CachedLevels.Valid s ->
  Extends levels base later m ->
  NameLevelInvariant names later m ->
  pinned m = pinned base ->
  AguaLPendingLqSlots.Valid m names later (pinned m) ->
  Relation levels base m s.
Proof.
  intros Cache Growth State Pin Slots. split; [exact Cache|].
  exists later,names. split; [|exact Slots].
  exact (conj Growth (conj State (conj Pin (AguaLPendingLqSlots.entries _ _ _ _ Slots)))).
Qed.

Theorem cached levels base m s k x y replies t :
  Relation levels base m s ->
  physicalLevelView base (pinned base) = Some NodeZero ->
  ((exists slot steps, memoFindModel schema m x y = [W 0;slot;steps]) ->
    y = pinned m -> head_word replies = W 2 -> exists u, PhysicalLevel m x u) ->
  run AguaCheckerSourceProgram k "lvl_eq_c" [x;y] m = Ok (replies,t) ->
  Relation levels base t s.
Proof.
  intros (Cache & later & names & (Growth & State & Same & _) & Slots)
    Pin Inputs Call.
  pose proof (AguaLPendingGuardFrame.preserved k "lvl_eq_c" _ _ _ _ eq_refl Call) as Frame.
  pose proof (pin_step k "lvl_eq_c" _ _ _ _ eq_refl Call) as Keep.
  apply (rebuild levels base later names t s Cache
    (hoist _ _ _ _ _ Growth Frame)
    (AguaLPendingInvariantFrames.hoist _ _ _ _ Frame State) (eq_trans Keep Same)).
  rewrite Keep. refine (AguaLPendingLqArbitrary.cached _ _ _ _ _ _ _ _ _ Slots _ Call).
  intros Miss Key Answer. exact (conj State (conj (pin_retained _ _ _ _ Growth Pin Same)
    (Inputs Miss Key Answer))).
Qed.

Theorem accepted levels base m s k x u replies t :
  Relation levels base m s ->
  physicalLevelView base (pinned base) = Some NodeZero ->
  PhysicalLevel m x u ->
  run AguaCheckerSourceProgram k "lvl_eq_c" [x;pinned m] m = Ok (replies,t) ->
  head_word replies = W 2 ->
  exists next,
    CachedLevels.isEquivLM u Syntax.LZero s = BlockInstallation.ret (Some true,next) /\
    Relation levels base t next.
Proof.
  intros (Cache & later & names & (Growth & State & Same & _) & Slots)
    Pin Read Call Answer.
  pose proof (AguaLPendingGuardFrame.preserved k "lvl_eq_c" _ _ _ _ eq_refl Call) as Frame.
  pose proof (AguaLPendingLevelMemo.answer _ _ _ _ _ _ Call Answer) as Trace.
  destruct (AguaLPendingLqPositive.trace _ _ _ _ _ _ _ Slots State Read
    (pin_retained _ _ _ _ Growth Pin Same) Trace) as (Yes & After & Keep).
  destruct (CachedLevels.correct u Syntax.LZero s Cache) as (next & Result & Valid).
  exists next. split; [rewrite Yes in Result; exact Result|].
  exact (rebuild levels base later names t next Valid (hoist _ _ _ _ _ Growth Frame)
    (AguaLPendingInvariantFrames.hoist _ _ _ _ Frame State) (eq_trans Keep Same) After).
Qed.
End AguaLPendingLqTransfer.
Print Assumptions
  AguaLPendingLqTransfer.hoist
  AguaLPendingLqTransfer.rebuild
  AguaLPendingLqTransfer.cached
  AguaLPendingLqTransfer.accepted.
