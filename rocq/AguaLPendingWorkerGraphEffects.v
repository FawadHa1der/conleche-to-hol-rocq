(** A fresh positive miss uses a heap read only for a nonzero left
    operand. A verified zero node has a one-step read, including a
    repeated query of the pinned handle. The successful root supplies
    both graph extensions and the common final graph. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelGraphExtension
  AguaLArenaNameLevelInvariant AguaLArenaLevelPhysicalNodes AguaLArenaPhysicalLevelDenotation
  AguaLArenaMemoFindFunction AguaLPendingValueCalls AguaLPendingCoreCalls
  AguaLPendingReadbackGrowth AguaLPendingLevelMemo AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow AguaLPendingWorkerGraphPath
  AguaCheckerSourceProgram Syntax AguaLPendingGuardLevels AguaLPendingLqSites AguaLPendingLqBoundary.
Import ListNotations X64Words AguaL AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelGraphExtension
  AguaLArenaNameLevelInvariant AguaLArenaLevelPhysicalNodes AguaLArenaPhysicalLevelDenotation
  AguaLArenaMemoFindFunction AguaLPendingValueCalls AguaLPendingCoreCalls
  AguaLPendingReadbackGrowth AguaLPendingLevelMemo AguaLPendingGraphState AguaLPendingLqPath
  AguaLPendingWorkerGraphCode AguaLPendingWorkerGraphFlow AguaLPendingWorkerGraphPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerGraphEffects.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram W U run exec invoke physicalLevelView pinned.

Definition Readable m x :=
  exists nf lf u, denotePhysicalLevel m nf lf x = Some u.
Lemma read_zero m x : physicalLevelView m x = Some NodeZero -> Readable m x.
Proof.
  intro Seen. exists 0%nat,1%nat,Syntax.LZero. cbn [denotePhysicalLevel]. rewrite Seen. reflexivity.
Qed.

Lemma to_level y m x : Observed y m -> Readable m x -> exists u, PhysicalLevel m x u.
Proof.
  intros [State _] (nf & lf & u & Read).
  pose proof (invariant_levels _ _ _ State) as Stores.
  exists u,(lg y). split; [exact Stores|]. exists nf,lf.
  rewrite <- (physical_level_syntax_readback _ _ _ Stores). exact Read.
Qed.

Definition Misses root fuel args initial base :=
  forall owner k outputs a b s x answers after,
    Reach root fuel args initial owner (Datatypes.S k) (Call outputs "lvl_eq_c" [a;b]) s ->
    AguaLPendingLqSites.Site owner a b ->
    evalArgs [a;b] s = Ok [x;pinned base] ->
    run P k "lvl_eq_c" [x;pinned base] (heap s) = Ok (answers,after) ->
    head_word answers = W 2 ->
    (exists slot steps, memoFindModel schema (heap s) x (pinned base) = [W 0;slot;steps]) ->
    x <> pinned base -> physicalLevelView (heap s) x <> Some NodeZero ->
    Readable (heap s) x.

Definition Required root fuel args initial base :=
  Leaves root fuel args initial /\ Misses root fuel args initial base.

Lemma read_site m x z : physicalLevelView m z = Some NodeZero ->
  (x <> z -> physicalLevelView m x <> Some NodeZero -> Readable m x) -> Readable m x.
Proof.
  intros Pin Missing. destruct (X64Words.eqb x z) eqn:E.
  - apply X64Words.eqb_spec in E. subst x. exact (read_zero _ _ Pin).
  - apply X64Words.eqb_false in E. specialize (Missing E).
    assert (Cases : physicalLevelView m x = Some NodeZero \/
      physicalLevelView m x <> Some NodeZero).
    { destruct (physicalLevelView m x) as [n|]; [destruct n|];
        first [left;reflexivity|right;discriminate]. }
    destruct Cases as [Zero|Other]; [exact (read_zero _ _ Zero)|exact (Missing Other)].
Qed.

Theorem effects root fuel args initial replies t base original :
  ordinary root = true -> physicalLevelView base (pinned base) = Some NodeZero ->
  Required root fuel args initial base ->
  run P fuel root args initial = Ok (replies,t) ->
  AguaLPendingLqBoundary.Effects root fuel args initial base original t.
Proof.
  intros Allowed Pin [Support Reads] Run current
    (oldNames & names & oldLists & lists & oldGraph & graph & Orig & Now &
     _ & Lists & _ & Exprs & _ & Initial & _).
  set (x := Graphs names current lists graph).
  assert (Seen : Observed x initial) by exact (conj Now (conj Lists Exprs)).
  destruct (growth root fuel args initial Support x replies t Allowed Run Seen)
    as (z & Final & More).
  exists (lg z),(ng z). split; [exact (transport _ _ _ _ Seen Final More)|].
  split; [exact (proj1 Final)|].
  intros owner k outputs a b s h answers after Path Site Args Call Yes Miss.
  destruct (location root fuel args initial x t Support replies owner k outputs a b s
    Allowed Run Seen Path) as (y & AtSite & Before & After).
  pose proof (align _ _ _ After Final) as Extend.
  assert (Prefix : LevelViewsExtend original (lg y)).
  { intros key node d View. exact (proj1 (proj2 Before) _ _ _ (Initial _ _ _ View)). }
  assert (Zero : physicalLevelView (heap s) (pinned base) = Some NodeZero).
  { destruct (AguaLPendingGuardLevels.node _ _ _ _ (invariant_levels _ _ _ Orig) Pin)
      as [d View].
    rewrite (physical_level_view_stores _ _ _ (invariant_levels _ _ _ (proj1 AtSite))),
      (Prefix _ _ _ View). reflexivity. }
  destruct (to_level y _ h AtSite (read_site _ _ _ Zero
    (Reads _ _ _ _ _ _ _ _ _ Path Site Args Call Yes Miss))) as [u Input].
  exists (ng y),(lg y),u.
  exact (conj (proj1 AtSite) (conj Prefix
    (conj (proj1 Extend) (conj (proj1 (proj2 Extend)) Input)))).
Qed.
End AguaLPendingWorkerGraphEffects.
Print Assumptions AguaLPendingWorkerGraphEffects.read_site
  AguaLPendingWorkerGraphEffects.effects.
