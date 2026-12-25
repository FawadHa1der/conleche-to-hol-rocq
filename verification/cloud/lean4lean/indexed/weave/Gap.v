(** A fixed query on two accepted definitions distinguishes the two
    public policies at the same depth. Inlining always terminates. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy SemanticModel.
From Joint Require Import Arrows BottomWorld BottomView PrefixMatchAlias SeedTower.
From Joint Require DLeafSimple.
From Zeta Require LetCases.
From Relay Require GraphResult.
From Least Require Compute.
From Weave Require Pair PairCert FrameCost Iter Repeat.
From Weave Require Import Witness.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma typed k : Arrows.typed (DLeafSimple.compatible bit) [] (PairCert.inline b op Iter.pass (Iter.top k) id) b.
Proof.
  apply (@elimT _ _ op);[apply introT,Iter.typed|].
  apply (@elimT _ _ b);[apply introT,Iter.inner|apply Witness.typed].
Qed.

Lemma inline k f :
  whnf f [] [] empty_context (body (PairCert.inline b op Iter.pass (Iter.top k) id))=
  if k+3<=?f then Accept (body id) else Decline OutOfFuel.
Proof.
  rewrite (@Compute.exact [] _ b (typed k) [] [] empty_context f (@GraphResult.bindings [])).
  destruct (@Iter.inline [] k id Witness.typed) as [need out].
  rewrite need,out. now replace (k+3) with (S (S (S k))) by lia.
Qed.

Lemma strict : whnf_round_limit NormalReduction < whnf_round_limit EagerReduction.
Proof.
  destruct SeedTower.window as (_&le&lt). exact (Nat.le_lt_trans _ _ _ le lt).
Qed.

Lemma next n e : (exists k,n=S (S (S k))) -> n<e -> exists k,k+3=S n /\ k+3<=e.
Proof. intros [k eq] lt. exists (S k). lia. Qed.

Theorem split_policy :
  exists k, k+3=S (whnf_round_limit NormalReduction) /\
    Pair.executes b op b Iter.pass (Iter.top k) [] id 2 /\
    (forall f,whnf f (Repeat.table k) [] empty_context (Pair.query id)=Decline OutOfFuel) /\
    whnf_method (checker_mode EagerReduction 3 (Repeat.table k) []) empty_context (Pair.query id)=
      Accept (body id) /\
    whnf (k+3) [] [] empty_context (body (PairCert.inline b op Iter.pass (Iter.top k) id))=
      Accept (body id).
Proof.
  destruct (next (LetCases.enough NormalReduction) strict) as (k&edge&fits).
  exists k. split;[exact edge|]. split;[apply Iter.admitted|]. split.
  - intro f. rewrite Repeat.public,edge.
    now rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r _)).
  - split.
    + rewrite Repeat.method. now rewrite (proj2 (Nat.leb_le _ _) fits).
    + now rewrite inline,Nat.leb_refl.
Qed.

Theorem overflow mode :
  exists k, Pair.executes b op b Iter.pass (Iter.top k) [] id 2 /\
    (forall p ps g f,
      whnf_method (checker_mode mode f (Repeat.table k) ps) g (Pair.query p)=Decline OutOfFuel) /\
    whnf (k+3) [] [] empty_context (body (PairCert.inline b op Iter.pass (Iter.top k) id))=
      Accept (body id).
Proof.
  destruct (@next _ _ (LetCases.enough mode) (Nat.lt_succ_diag_r _)) as (k&edge&_).
  exists k. split;[apply Iter.admitted|]. split.
  - intros. rewrite Repeat.method,edge. now rewrite (proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r _)).
  - now rewrite inline,Nat.leb_refl.
Qed.

Print Assumptions typed.
Print Assumptions inline.
Print Assumptions strict.
Print Assumptions next.
Print Assumptions split_policy.
Print Assumptions overflow.
