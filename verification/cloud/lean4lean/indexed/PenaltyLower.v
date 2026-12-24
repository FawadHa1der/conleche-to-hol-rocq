(** The extra calibration question is indispensable without a
    depth promise, even with no ceiling on the allowed coordinates. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum HiddenModel HiddenCount HiddenSolve SharedCNF ZeroFace SparseGate
  SparseQueries SparseLast SparseLastCost SparseCap SparseUpper SparseRank.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import PenaltyRay PenaltyUpper PenaltyHeight PenaltyDelay.

Lemma pay_first d xs n (f:nat -> machine n) :
  0 < d -> 0 < val xs (input d) -> uniform d (query xs f) ->
  2^d+1 <= n.
Proof.
  intros big pos ok.
  set (rest := simulator d (cost xs) (f (val xs (input d) + cost xs))).
  apply (@SparseLastCost.lower d collapsed n rest big (or_intror eq_refl)).
  intros v wf dep. unfold rest. rewrite mimic.
  rewrite <- (@invariant d (cost xs) v wf).
  rewrite <- (ok _ (delay_scoped _ wf)). cbn [run]. now rewrite (hides wf dep pos).
Qed.

(** After a zero-input question we can simulate two answers for
    free on the word family. The second is masked if necessary. *)
Lemma pay_second d xs ys n (f:nat -> machine (S n)) (g:nat -> machine n) :
  0 < d -> val xs (input d) = 0 -> f 1 = query ys g ->
  uniform d (query xs f) -> 2^d <= n.
Proof.
  intros big zero eq ok.
  set (reply := if val ys (input d) =? 0 then 1 else val ys (input d) + cost ys).
  set (rest := simulator d (cost ys) (g reply)).
  assert (solve : forall v, competitors d v ->
            (run rest v = true <-> collapsed (world_at d v))).
  { intros v ready. pose proof (proj1 ready) as wf.
    unfold rest. rewrite mimic. rewrite <- (@invariant d (cost ys) v wf).
    rewrite <- (ok _ (delay_scoped _ wf)). cbn [run].
    rewrite (@zero_same d xs v (cost ys) ready zero), eq. cbn [run].
    rewrite (@common d ys v ready). reflexivity. }
  apply (@SparseQueries.lower d n rest).
  intros w <- same. apply (proj2 (below (length w))), (proj1 (solve _ (reference _))).
  rewrite <- same. apply (proj2 (solve _ (@rival w big))). exact (proj2 (above w)).
Qed.

Lemma few d n (t:machine n) : 0 < d -> uniform d t -> 2^d+1 <= n.
Proof.
  intros big ok.
  exact (@SparseLastCost.lower d collapsed n t big (or_intror eq_refl)
           (fun v wf _ => ok _ wf)).
Qed.

Theorem extra d n (t:machine n) : 0 < d -> uniform d t -> 2^d+2 <= n.
Proof.
  intros big ok. pose proof (few big ok) as lo.
  pose proof (Nat.pow_nonzero 2 d ltac:(lia)) as nz.
  destruct t as [b|n xs f];[lia|].
  destruct (Nat.eq_dec (val xs (input d)) 0) as [zero|pos].
  - destruct n as [|n];[lia|].
    assert (shape : forall k (m:machine (S k)), exists ys g, m = query ys g).
    { intros k m. refine (match m as y in machine j return
        match j as l return machine l -> Prop with
        | 0 => fun _ => True
        | S a => fun z => exists ys g, z = query ys g
        end y with
        | stop _ => I
        | query ys g => ex_intro _ ys (ex_intro _ g eq_refl)
        end). }
    destruct (shape n (f 1)) as (ys & g & eq).
    pose proof (@pay_second d xs ys n f g big zero eq ok). lia.
  - pose proof (@pay_first d xs n f big ltac:(lia) ok). lia.
Qed.

Print Assumptions pay_first.
Print Assumptions pay_second.
Print Assumptions few.
Print Assumptions extra.
