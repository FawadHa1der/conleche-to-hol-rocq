(** A successful level guard runs a physical comparison on a miss
    and writes exactly its positive result. A hit needs no write.
    Earlier stamped entries survive both the rehash and the rest of the
    guard. The guard starts with the slot invariant for the current
    arena graph. Establishing it across infer and whnf is separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import AguaLPendingInvariantFrames
  Syntax LevelCompare X64Words AguaL
  AguaLArenaNameLevelInvariant AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLAllocationFrame AguaLHoistFrame AguaLPendingValueCalls
  AguaLPendingCoreCalls AguaLPendingLevelMemo AguaLPendingGuardFrame
  AguaLPendingGuardSlice AguaLPendingGuardWrites AguaLPendingGuardGraphs
  AguaLPendingGuardIntegration AguaLPendingGuardEpoch AguaLPendingGuardOrigin
  AguaLPendingGuardStaged AguaLPendingLqSlots AguaLPendingLqFrame
  AguaLPendingLqInvoke.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaLevelGraph
  AguaLArenaLevelPhysicalNodes AguaLAllocationFrame AguaLHoistFrame
  AguaLPendingValueCalls AguaLPendingCoreCalls AguaLPendingLevelMemo
  AguaLPendingGuardWrites AguaLPendingGuardIntegration AguaLPendingGuardEpoch
  AguaLPendingGuardOrigin AguaLPendingGuardStaged AguaLPendingLqSlots.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingLqPositive.

Local Opaque W U add mul invoke run pinned physicalLevelView UniverseCompare.isEquiv.

Lemma compared k x z m t names levels u :
  Valid m names levels z ->
  NameLevelInvariant names levels m -> PhysicalLevel m x u ->
  physicalLevelView m z = Some NodeZero ->
  Compared k x z m t -> Valid t names levels z /\ pinned t = pinned m.
Proof.
  intros Good State Input Zero Calls.
  pose proof (AguaLPendingGuardOrigin.fresh _ _ _ _ _ _ _ _ State Input Zero Calls)
    as Provenance.
  destruct Calls as (n & answers & middle & slots & writes & _ & Eq & _ & Find & _ & Put).
  split.
  - exact (AguaLPendingLqInvoke.find_put n middle names levels z x z
      (sub (W 2) (W 1)) slots writes t
      (AguaLPendingLqFrame.framed _ _ _ _ _
        (AguaLPendingLqFrame.comparison _ _ _ _ _ _ Eq) Good)
      (fun _ _ => Provenance) Find Put).
  - rewrite (pin_step n "lq_put" _ _ _ _ eq_refl Put),
      (pin_step n "lvl_eq" _ _ _ _ eq_refl Eq). reflexivity.
Qed.

Theorem writes k x m t names levels u :
  Valid m names levels (pinned m) ->
  NameLevelInvariant names levels m -> PhysicalLevel m x u ->
  physicalLevelView m (pinned m) = Some NodeZero ->
  Writes k x m t names levels.
Proof.
  intros Good State Input Zero n _ Calls.
  destruct (compared _ _ _ _ _ _ _ _ Good State Input Zero Calls) as [After Pin].
  rewrite Pin. exact (AguaLPendingLqSlots.entries _ _ _ _ After).
Qed.

Theorem trace k x m t names levels u :
  Valid m names levels (pinned m) ->
  NameLevelInvariant names levels m -> PhysicalLevel m x u ->
  physicalLevelView m (pinned m) = Some NodeZero ->
  AguaLPendingLevelMemo.Trace k x (pinned m) m t ->
  UniverseCompare.isEquiv u Syntax.LZero = Some true /\
  Valid t names levels (pinned t) /\ pinned t = pinned m.
Proof.
  intros Good State Input Zero Calls. split.
  - exact (AguaLPendingGuardOrigin.comparison _ _ _ _ _ _ _ State Input Zero
      (AguaLPendingLqSlots.entries _ _ _ _ Good) Calls).
  - destruct Calls as (n & slot & steps & _ & [Hit|Miss]).
    + destruct Hit as (_ & _ & ->). exact (conj Good eq_refl).
    + destruct (compared _ _ _ _ _ _ _ _ Good State Input Zero (proj2 Miss)) as [After Pin].
      rewrite Pin. exact (conj After eq_refl).
Qed.

Theorem guards k v g group x m next names levels u :
  Live g group m ->
  Valid m names levels (pinned m) ->
  NameLevelInvariant names levels m -> PhysicalLevel m x u ->
  physicalLevelView m (pinned m) = Some NodeZero ->
  Guards k v g (value_word group) x m next ->
  UniverseCompare.isEquiv u Syntax.LZero = Some true /\
  Valid next names levels (pinned next) /\ pinned next = pinned m /\
  NameLevelInvariant names levels next.
Proof.
  intros Decode Good State Input Zero Calls.
  destruct (AguaLPendingGuardFrame.copy _ _ _ _ _ _ _ Decode Calls)
    as (n & mid & off & len & loaded & bounded & tested & verified &
      _ & Trace & First & _ & Vector & A & B & C & D).
  destruct (trace _ _ _ _ _ _ _ Good State Input Zero Trace) as (Yes & AtMid & Same).
  destruct (AguaLPendingGuardSlice.frame _ _ _ _ _ Vector) as [Alloc _].
  pose proof (AguaLPendingGuardWrites.traversals _ _ _ _ _ _ _ _ _ _ A B C D) as F.
  destruct (AguaLPendingGuardEpoch.unchanged _ _ _ Alloc F) as (_ & _ & Pin).
  split; [exact Yes|]. split.
  - rewrite Pin. exact (AguaLPendingLqFrame.framed _ _ _ _ _
      (AguaLPendingLqFrame.suffix _ _ _ Alloc F) AtMid).
  - split; [exact (eq_trans Pin Same)|].
    exact (AguaLPendingGuardGraphs.shared _ _ _ _ F
      (AguaLPendingInvariantFrames.hoist _ _ _ _
        (AguaLHoistFrame.trans _ _ _ First (allocation_hoist _ _ Alloc)) State)).
Qed.
End AguaLPendingLqPositive.
Print Assumptions
  AguaLPendingLqPositive.compared
  AguaLPendingLqPositive.writes
  AguaLPendingLqPositive.trace
  AguaLPendingLqPositive.guards.
