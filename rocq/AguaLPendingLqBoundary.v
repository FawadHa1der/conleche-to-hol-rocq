(** Reduce the worker cache postcondition to actual site inputs,
    extension of observed graphs over the root call and validity of
    the logical result's level cache. The original worker row supplies
    both expressions at the final heap. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL Syntax CachedState CachedLevels
  AguaLArenaNameLevelInvariant AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelPhysicalNodes AguaLArenaMemoFindFunction AguaLPendingValueCalls
  AguaLPendingCoreCalls AguaLPendingReadbackGrowth AguaLPendingReady
  AguaLPendingRichQueue AguaLPendingDecode AguaLPendingWorker
  AguaLPendingLevelMemo AguaLPendingGuardEpoch AguaLPendingGuardOrigin
  AguaLPendingPinFrame AguaLPendingLqSlots AguaLPendingLqEntry
  AguaLPendingLqTransfer AguaLPendingLqGrowth AguaLPendingLqSites
  AguaLPendingLqSiteStep AguaLPendingLqPath AguaLPendingLqRecursive
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes AguaLArenaMemoFindFunction
  AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingReadbackGrowth
  AguaLPendingReady AguaLPendingRichQueue AguaLPendingDecode AguaLPendingWorker
  AguaLPendingLevelMemo AguaLPendingGuardEpoch AguaLPendingGuardOrigin
  AguaLPendingLqEntry AguaLPendingLqSites AguaLPendingLqPath.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqBoundary.

Local Opaque AguaCheckerSourceProgram W U run exec invoke pinned physicalLevelView.
Local Notation P := AguaCheckerSourceProgram.

(** The pointwise condition does not mention any memo invariant on
    exit. Only level/name observations at fresh positive misses need
    to extend to the final heap. *)
Definition Paths root fuel args m base original final names :=
  forall owner k outputs a b s x answers after,
    Reach root fuel args m owner (Datatypes.S k) (Call outputs "lvl_eq_c" [a;b]) s ->
    Site owner a b ->
    evalArgs [a;b] s = Ok [x;pinned base] ->
    run P k "lvl_eq_c" [x;pinned base] (heap s) = Ok (answers,after) ->
    head_word answers = W 2 ->
    (exists slot steps, memoFindModel schema (heap s) x (pinned base) = [W 0;slot;steps]) ->
    exists localNames localLevels u,
      NameLevelInvariant localNames localLevels (heap s) /\
      LevelViewsExtend original localLevels /\
      AguaLArenaNameGraphExtension.NameViewsExtend localNames names /\
      LevelViewsExtend localLevels final /\
      PhysicalLevel (heap s) x u.

Definition Effects root fuel args m base original t :=
  forall current, Extends original base current m ->
    exists final names,
      Extends current m final t /\
      NameLevelInvariant names final t /\
      Paths root fuel args m base original final names.

Lemma inputs root fuel args m base original current final names :
  physicalLevelView base (pinned base) = Some NodeZero ->
  Extends original base current m ->
  Paths root fuel args m base original final names ->
  Inputs root fuel args m names final (pinned base).
Proof.
  intros Pin (old & _ & _ & _ & _ & _ & Start & _) Read
    owner k outputs a b s x answers after Path SiteAt Args Call Yes Miss.
  destruct (Read _ _ _ _ _ _ _ _ _ Path SiteAt Args Call Yes Miss) as
    (localNames & localLevels & u & State & First & Names & Last & Seen).
  exists localNames,localLevels,u. split; [exact Names|]. split; [exact Last|].
  split; [exact State|]. split; [exact Seen|].
  rewrite (physical_level_view_stores _ _ _ (invariant_levels _ _ _ Start)) in Pin.
  rewrite (physical_level_view_stores _ _ _ (invariant_levels _ _ _ State)).
  destruct (AguaLArenaLevelGraph.levelView original (pinned base))
    as [[node d]|] eqn:View; [|discriminate].
  rewrite (First _ _ _ View). exact Pin.
Qed.

Theorem preserved root fuel args m replies t original base s next :
  core root = true -> AguaLPendingPinFrame.safe root = true ->
  Relation original base m s ->
  physicalLevelView base (pinned base) = Some NodeZero ->
  Effects root fuel args m base original t ->
  CachedLevels.Valid next ->
  run P fuel root args m = Ok (replies,t) ->
  Relation original base t next.
Proof.
  intros Selected Safe (_ & current & old & (Growth & State & Same & _) & Valid)
    Pin Body Pure Run.
  destruct (Body current Growth) as (final & names & Extend & After & Sites).
  pose proof (AguaLPendingLqGrowth.lift_names _ _ _ _ _ _ Extend State After) as Names.
  pose proof (AguaLPendingLqGrowth.compose _ _ _ _ _ _ Growth Extend) as EndGrowth.
  pose proof (eq_trans (pin_step _ _ _ _ _ _ Safe Run) Same) as Keep.
  apply (AguaLPendingLqTransfer.rebuild _ _ _ _ _ _ Pure EndGrowth After Keep).
  rewrite Keep. rewrite Same in Valid.
  destruct Extend as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Levels & _).
  exact (AguaLPendingLqRecursive.preserved _ _ _ _ _ _ _ _ _ Selected
    (AguaLPendingLqSlots.extend _ _ _ _ _ _ Names Levels Valid)
    (inputs _ _ _ _ _ _ _ _ _ Pin Growth Sites) Run).
Qed.

Theorem worker root fuel args m replies t original base s next ds pc entry :
  core root = true -> AguaLPendingPinFrame.safe root = true ->
  RowsAt original base ds pc -> at_position ds pc entry ->
  Relation original base m s ->
  physicalLevelView base (pinned base) = Some NodeZero ->
  Effects root fuel args m base original t ->
  CachedLevels.Valid next ->
  run P fuel root args m = Ok (replies,t) ->
  Inv (Relation original base) PhysicalExpr entry (vg pc) t next.
Proof.
  intros Selected Safe Rows Position Before Pin Growth Pure Run.
  pose proof (preserved _ _ _ _ _ _ _ _ _ _ Selected Safe Before Pin Growth Pure Run) as Final.
  pose proof Final as State.
  destruct State as (_ & later & names & (Extend & _) & _).
  exact (AguaLPendingLqGrowth.recover _ _ _ _ _ _ _ _ _ Rows Position Extend Final).
Qed.
End AguaLPendingLqBoundary.
Print Assumptions
  AguaLPendingLqBoundary.inputs
  AguaLPendingLqBoundary.preserved
  AguaLPendingLqBoundary.worker.
