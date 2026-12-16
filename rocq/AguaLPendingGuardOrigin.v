(** The memo hit obligation is reduced to provenance of concrete positive
    entries. A witness contains lvl_eq plus lq_find and lq_put on
    readable keys and a graph extension. It provides no time ordering
    or last-writer guarantee by itself. The output need not
    carry a semantic certificate. Origin can be established on a miss
    and transported through subsequent graph extensions. *)
From Stdlib Require Import ZArith.ZArith Lists.List.
From ConLeche Require Import Syntax LevelCompare X64Words AguaL
  AguaLArenaNameLevelInvariant AguaLArenaNameGraphExtension
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysicalNodes
  AguaLArenaLevelSyntax AguaLArenaLevelDenotation
  AguaLArenaMemoLayout AguaLArenaMemoFindFunction AguaLLevelZeroSemantics AguaLFrontLevelMeaning
  AguaLPendingReadbackGrowth AguaLPendingCoreCalls AguaLPendingLevelMemo
  AguaLPendingGuardOpen AguaLPendingGuardLevels AguaLPendingGuardSound
  AguaLPendingGuardReachable.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant
  AguaLArenaNameGraphExtension AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelSyntax AguaLArenaLevelDenotation
  AguaLArenaMemoLayout AguaLArenaMemoFindFunction AguaLLevelZeroSemantics
  AguaLFrontLevelMeaning AguaLPendingReadbackGrowth AguaLPendingCoreCalls
  AguaLPendingLevelMemo AguaLPendingGuardLevels.
Unset Implicit Arguments.
Module AguaLPendingGuardOrigin.

Local Opaque W U levelView physicalLevelView run memoSlotStamp memoStamp
  memoKey1 memoKey2 memoValue pinned UniverseCompare.isEquiv.

Definition Origin names levels x z :=
  exists old first m u k t,
    NameLevelInvariant old first m /\
    NameViewsExtend old names /\ LevelViewsExtend first levels /\
    PhysicalLevel m x u /\ physicalLevelView m z = Some NodeZero /\
    Compared k x z m t.

Definition Entries m names levels z :=
  forall x slot steps,
    memoFindModel schema m x z = [W 1;slot;steps] ->
    memoValue schema m slot <> W 0 -> Origin names levels x z.

Lemma fresh names levels m x z u k t :
  NameLevelInvariant names levels m -> PhysicalLevel m x u ->
  physicalLevelView m z = Some NodeZero ->
  Compared k x z m t -> Origin names levels x z.
Proof.
  intros State Input Zero Written.
  exists names,levels,m,u,k,t. split; [exact State|].
  split; [intros h n H; exact H|]. split; [intros h n d H; exact H|].
  exact (conj Input (conj Zero Written)).
Qed.

Lemma carry names levels later next x z :
  NameViewsExtend names later -> LevelViewsExtend levels next ->
  Origin names levels x z -> Origin later next x z.
Proof.
  intros Names Levels (old & first & m & u & k & t & State & Views & Nodes & Rest).
  exists old,first,m,u,k,t. split; [exact State|].
  split; [intros h n H; exact (Names _ _ (Views _ _ H))|].
  split; [intros h n d H; exact (Levels _ _ _ (Nodes _ _ _ H))|exact Rest].
Qed.

Lemma zero_value names levels m x u :
  NameLevelInvariant names levels m -> PhysicalLevel m x u ->
  Origin names levels x (pinned m) -> LevelZero u.
Proof.
  intros Now Input (old & first & before & v & k & t & State & Names & Levels &
    Value & Pinned & n & answers & compared & slots & writes & _ & Call & Answer & _).
  pose proof (agree _ _ _ _ (invariant_levels _ _ _ State) Value) as Read.
  destruct (node _ _ _ _ (invariant_levels _ _ _ State) Pinned) as [d Zero].
  assert (Right : FrontLevelMeaning first before (pinned m) Syntax.LZero).
  { exists 0,1. unfold denoteSyntaxLevel.
    cbn [denoteLevel]. rewrite Zero. reflexivity. }
  pose proof (AguaLPendingGuardOpen.accepted _ _ _ _ _ _ _ _ _
    State Read Right Call Answer) as Sound.
  rewrite <- (retained _ _ _ _ _ _ _ _ _ State Now Names Levels Read Input).
  exact Sound.
Qed.

Lemma pin_retained levels base later m :
  Extends levels base later m ->
  physicalLevelView base (pinned base) = Some NodeZero ->
  pinned m = pinned base -> physicalLevelView m (pinned m) = Some NodeZero.
Proof.
  intros (old & names & lists & more & graph & graph' & State & Now &
    _ & _ & _ & _ & _ & Views & _) Zero Same.
  destruct (node _ _ _ _ (invariant_levels _ _ _ State) Zero) as [d Read].
  rewrite Same, (physical_level_view_stores _ _ _ (invariant_levels _ _ _ Now)),
    (Views _ _ _ Read). reflexivity.
Qed.

Theorem cache names levels m k x u compared :
  NameLevelInvariant names levels m -> PhysicalLevel m x u ->
  physicalLevelView m (pinned m) = Some NodeZero ->
  Entries m names levels (pinned m) ->
  AguaLPendingGuardReachable.Cache k m x u compared.
Proof.
  intros State Input Zero Valid. split.
  - intros slot steps Probe (_ & _ & _ & Cell) _.
    pose proof (Valid x slot steps Probe Cell) as Prior.
    exact (zero_value _ _ _ _ _ State Input Prior).
  - intros n slot steps _ _ _.
    destruct (node _ _ _ _ (invariant_levels _ _ _ State) Zero) as [d Read].
    exact (AguaLPendingGuardOpen.inputs _ _ _ _ _ _ State
      (agree _ _ _ _ (invariant_levels _ _ _ State) Input) Read).
Qed.

Theorem comparison names levels m k x u compared :
  NameLevelInvariant names levels m -> PhysicalLevel m x u ->
  physicalLevelView m (pinned m) = Some NodeZero ->
  Entries m names levels (pinned m) ->
  AguaLPendingLevelMemo.Trace k x (pinned m) m compared ->
  UniverseCompare.isEquiv u Syntax.LZero = Some true.
Proof.
  intros State Input Zero Valid Calls.
  exact (AguaLPendingGuardReachable.equivalence k m x u compared Calls
    (cache names levels m k x u compared State Input Zero Valid)).
Qed.
End AguaLPendingGuardOrigin.
Print Assumptions
  AguaLPendingGuardOrigin.fresh
  AguaLPendingGuardOrigin.carry
  AguaLPendingGuardOrigin.zero_value
  AguaLPendingGuardOrigin.pin_retained
  AguaLPendingGuardOrigin.cache
  AguaLPendingGuardOrigin.comparison.
