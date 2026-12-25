(** A query may use old names even if no request mentions them.
    Put those roots into the initial demand before backward pruning. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomView PrefixMatchAlias SeedTower ComposeData PickTable
  SliceNames SliceRaw SliceDemand SlicePrune.
From Joint Require PickRead AppendPickBatch SliceGrow.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition demand rs targets :=
  needed rs ++ filter (outside (map title rs)) targets.
Definition select a env rs targets :=
  prune env (rev (SliceGrow.maximal a env)) (demand rs targets).
Definition supports p a env rs targets :=
  AppendPickBatch.grammar p a env rs /\ incl targets (p++map title rs).

Lemma sufficient p rs targets :
  incl (demand rs targets) p -> incl targets (p++map title rs).
Proof.
  intros sub n m. apply in_or_app.
  destruct (in_dec AutoPriorOrder.equal n (map title rs)) as [yes|no];[now right|].
  left. apply sub. apply in_or_app. right. apply filter_In. split;[assumption|now apply external].
Qed.

Lemma required p a env rs targets :
  supports p a env rs targets -> closed env p /\ incl (demand rs targets) p.
Proof.
  intros [form sub]. split.
  - exact (closure (proj1 (proj1 (raw _ _ _ _) form))).
  - intros n m. apply in_app_or in m as [root|extra].
    + exact (needs form root).
    + apply filter_In in extra as [hit away]. apply external in away.
      specialize (sub n hit). apply in_app_or in sub. tauto.
Qed.

Lemma extract p a env rs targets :
  supports p a env rs targets ->
  supports (select a env rs targets) a env rs targets /\
  least env (demand rs targets) (select a env rs targets).
Proof.
  intro ok. pose proof (proj2 (required ok)) as want.
  destruct ok as [form sub]. pose proof (proj1 (proj1 (raw _ _ _ _) form)) as old.
  assert (big:incl (demand rs targets) (SliceGrow.maximal a env)).
  { eapply incl_tran;[exact want|now apply SliceGrow.largest]. }
  destruct (@SlicePrune.complete env a _ (SliceGrow.safe _ _ _) _ big) as (vis & _ & min).
  split;[|exact min]. split;[|apply sufficient;exact (proj1 min)].
  refine (@SliceDemand.replace p _ a env rs form vis _).
  intros n m. apply (proj1 min). apply in_or_app. now left.
Qed.

Lemma narrow p q (xs:list name) :
  NoDup (p++xs) -> incl q p -> NoDup q -> NoDup (q++xs).
Proof.
  intros ok sub unique.
  assert (parts:NoDup xs /\ forall n,In n p -> ~ In n xs).
  { clear sub unique. induction p as [|x p ih].
    - split;[assumption|intros n []].
    - inversion ok as [|? ? away prev];subst. destruct (ih prev) as [nd dis].
      split;[assumption|]. intros n [<-|m];[|now apply dis].
      intro hit. apply away. apply in_or_app. now right. }
  apply NoDup_app;[assumption|exact (proj1 parts)|].
  intros n m. apply (proj2 parts). now apply sub.
Qed.

Print Assumptions sufficient.
Print Assumptions required.
Print Assumptions extract.
Print Assumptions narrow.
