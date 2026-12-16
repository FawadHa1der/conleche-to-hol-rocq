(** A two-word level memo can be checked slot by slot. We only need
    provenance for positive answers against the currently pinned zero
    level. Unrelated keys and negative answers remain unrestricted.
    Inactive slots may still hold values from a prior generation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout
  AguaLArenaMemoRelation AguaLArenaMemoFindFunction AguaLArenaMemoHitSlot
  AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension
  AguaLPendingLevelMemo AguaLPendingGuardOrigin.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout
  AguaLArenaMemoRelation AguaLArenaMemoFindFunction AguaLArenaMemoHitSlot
  AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension
  AguaLPendingLevelMemo AguaLPendingGuardOrigin.
Unset Implicit Arguments.
Module AguaLPendingLqSlots.

Local Opaque U W add mul memoFindModel memoStamp memoValue memoKey1 memoKey2 memoSlotStamp.

Definition New names levels z x y value :=
  y = z -> value <> W 0 -> Origin names levels x z.

Definition At m names levels z epoch base count :=
  forall j, InRegion base count j -> memoSlotStamp schema m j = epoch ->
    New names levels z (memoKey1 schema m j) (memoKey2 schema m j) (memoValue schema m j).

Definition Valid m names levels z :=
  MemoRegionOK schema m /\
    At m names levels z (memoStamp schema m) (memoBase schema m) (memoCount schema m).

Lemma entries m names levels z :
  Valid m names levels z -> Entries m names levels z.
Proof.
  intros [Region All] x slot steps Hit Nonzero.
  destruct (memo_model_hit_slot _ _ _ _ _ _ Region Hit) as (Inside & Live & First & Second).
  pose proof (All slot Inside Live Second Nonzero) as Source.
  rewrite First in Source. exact Source.
Qed.

Lemma extend m names levels z later next :
  NameViewsExtend names later -> LevelViewsExtend levels next ->
  Valid m names levels z -> Valid m later next z.
Proof.
  intros Names Nodes [Region All]. split; [exact Region|].
  intros j Inside Stamp Second Positive.
  exact (carry _ _ _ _ _ _ Names Nodes (All _ Inside Stamp Second Positive)).
Qed.
End AguaLPendingLqSlots.
Print Assumptions
  AguaLPendingLqSlots.entries
  AguaLPendingLqSlots.extend.
