(** Exact query/height tradeoff for adaptive depth-zero equality of
    triples over three parameters. The oracle returns all ranks. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak LevelAxis AdaptiveSupport
  AdaptiveTests AdaptiveOrder AdaptiveThree AdaptiveThreeTree AdaptiveLower AdaptiveExact.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import HeightLower HeightTree.

Lemma loosen b c n (t:machine n) : b <= c -> height b t -> height c t.
Proof.
  intros le. induction t as [out|n q next ih];[auto|].
  intros [low cont]. split.
  - eapply Forall_impl;[|exact low]. cbn. intros. lia.
  - intro a. apply ih,cont.
Qed.

Lemma pad b n m : n <= m -> forall t:machine n, height b t ->
  exists s:machine m, height b s /\ forall input, ask s input = ask t input.
Proof.
  induction 1 as [|m le ih];intros t low;[exists t;auto|].
  destruct (ih t low) as (s & small & same).
  exists (step [] (fun _ => s)). split;[split;[constructor|intro;assumption]|exact same].
Qed.

Definition feasible b n := exists t:machine n, height b t /\ solves t.

Lemma more b c n m : b <= c -> n <= m -> feasible b n -> feasible c m.
Proof.
  intros bc nm [t [low ok]].
  destruct (pad nm (loosen bc low)) as (s & small & same).
  exists s. split;[assumption|]. intros u v w a d e. rewrite same. apply ok;assumption.
Qed.

(** On Boolean assignments imax(x,y) is indistinguishable from y.
    This is a pointwise collision and defeats any finite adaptivity. *)
Definition guarded := VLIMax (VLParam 0) (VLParam 1).
Definition plain := VLParam 1.

Lemma blind n (t:machine n) :
  height 1 t ->
  ask t (row plain guarded plain) = ask t (row plain plain plain).
Proof.
  induction t as [out|n q next ih];[reflexivity|]. intros [low cont].
  assert (equal : val q guarded = val q plain).
  { destruct (on_grid 3 low) as [p [mem fit]].
    rewrite <-(@same_eval 3 q p fit guarded (proj1 (scoped 5))),
      <-(@same_eval 3 q p fit plain (proj1 (scoped 2))).
    cbn in mem. repeat destruct mem as [<-|mem];try contradiction;reflexivity. }
  cbn [ask]. unfold row at 1 3. rewrite equal. apply ih,cont.
Qed.

Lemma impossible n : ~feasible 1 n.
Proof.
  intros [t [low ok]].
  assert (a : admitted 3 plain) by exact (scoped 2).
  assert (b : admitted 3 guarded) by exact (scoped 5).
  assert (eq : vlevel_equiv plain guarded).
  { refine (proj1 (proj1 (ok _ _ _ a b a) _)). rewrite (blind low).
    apply (proj2 (ok _ _ _ a a a)). split;apply vlevel_equiv_refl. }
  specialize (eq [2;1;0]). discriminate.
Qed.

Theorem optimum n : feasible 2 n <-> 6 <= n.
Proof.
  split.
  - intro can. destruct (Nat.le_gt_cases n 5) as [le|gt];[|lia].
    destruct (more (Nat.le_refl _) le can) as [t [low ok]].
    exact (False_rect _ (HeightLower.lower low ok)).
  - intro le. apply (more (Nat.le_refl _) le). exists (compile 6 tree).
    exact (conj six HeightTree.correct).
Qed.

Theorem spectrum b n :
  feasible b n <-> (2 <= b /\ 6 <= n) \/ (3 <= b /\ 5 <= n).
Proof.
  split.
  - intro can. destruct (Nat.le_gt_cases b 1) as [small|big].
    { exfalso. exact (impossible (more small (Nat.le_refl _) can)). }
    destruct (Nat.eq_dec b 2) as [->|ne].
    + left. split;[lia|apply optimum,can].
    + right. split;[lia|]. apply AdaptiveExact.optimum. destruct can as [t [_ ok]]. now exists t.
  - intros [[low le]|[low le]].
    + apply (more low (Nat.le_refl n)),optimum,le.
    + apply (more low le). exists (compile 5 root). split;[exact five|].
      intros u v w a d e. rewrite simulate. exact (AdaptiveThreeTree.correct a d e).
Qed.

Print Assumptions loosen.
Print Assumptions pad.
Print Assumptions more.
Print Assumptions blind.
Print Assumptions impossible.
Print Assumptions optimum.
Print Assumptions spectrum.
