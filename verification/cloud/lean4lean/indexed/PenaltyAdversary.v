(** Every unrestricted numerical solver must pay for calibration
    on top of the word sweep, the conflict and the zero face. *)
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
From Joint Require Import PenaltyRay PenaltyUpper PenaltyDelay PenaltyCut
  PenaltySpectrum PenaltyRank PenaltyMask.
From Joint Require Import SparseConflictFamily.
From Joint Require SparseConflictCost.

Lemma charge d n (t:machine n) : 0 < d ->
  (forall v, competitors d v -> (run t v = true <-> rank_two (world_at d v))) ->
  2^d+1 <= n.
Proof.
  intros big solve. assert (no : run t (baseline d) = false).
  { apply not_true_is_false. rewrite (solve _ (reference d)). exact (proj1 (below d)). }
  assert (yes : forall w, In w (pool d) -> run t (positive d w) = true).
  { intros w m. destruct (@admissible d w big m) as [(wf & dep & hit) _].
    assert (ready : competitors d (positive d w)).
    { split;[exact wf|]. split;[exact dep|]. intros xs z.
      destruct (Nat.eq_dec (val xs (positive d w)) (val xs (baseline d))) as [same|diff].
      - rewrite same. exact (proj2 (proj2 (reference d)) xs z).
      - pose proof (proj2 (@identify d w xs big m diff)) as paid.
        unfold toll in paid. rewrite z in paid. discriminate. }
    exact (proj2 (solve _ ready) hit). }
  destruct (@population d big) as [nd len].
  destruct (@SparseConflictCost.late d n t big (pool d) nd ltac:(discriminate)
    (fun w mem => mem) no yes) as (w & m & hi).
  unfold word in hi. rewrite len in hi.
  pose proof (limit d t (positive d w)). lia.
Qed.

Lemma first_paid d xs n (f:nat -> machine n) :
  0 < d -> 0 < val xs (input d) -> all_solver d (query xs f) ->
  2^d+2 <= n.
Proof.
  intros big pos ok. set (rest := simulate d (cost xs) (f (val xs (mask d (cost xs))))).
  apply (@SparseConflictCost.lower d n rest big).
  intros v wf dep. unfold rest,rank_two.
  rewrite simulate_run, <- (@threshold d v 1 wf (le_n _) ltac:(lia)),
    <- (@preserves d (cost xs) v wf), <- (ok _ (PenaltyMask.scope _ wf)).
  cbn [run]. now rewrite (bounded_answer wf dep pos).
Qed.

Lemma second_paid d xs ys n (f:nat -> machine (S n)) (g:nat -> machine n) :
  0 < d -> val xs (input d) = 0 -> f 1 = query ys g ->
  all_solver d (query xs f) -> 2^d+1 <= n.
Proof.
  intros big z eq ok.
  set (reply := if val ys (input d) =? 0 then 1 else val ys (mask d (cost ys))).
  set (rest := simulate d (cost ys) (g reply)).
  apply (@charge d n rest big). intros v ready.
  destruct ready as [wf [dep hit]]. unfold rest,rank_two.
  rewrite simulate_run, <- (@threshold d v 1 wf (le_n _) ltac:(lia)),
    <- (@preserves d (cost ys) v wf), <- (ok _ (PenaltyMask.scope _ wf)).
  cbn [run]. rewrite (@PenaltyMask.zero d xs v (cost ys) (conj wf (conj dep hit)) z),eq.
  cbn [run]. unfold reply. destruct (Nat.eqb_spec (val ys (input d)) 0) as [zero|pos].
  - now rewrite (@PenaltyMask.zero d ys v (cost ys) (conj wf (conj dep hit)) zero).
  - now rewrite (@bounded_answer d ys v wf dep ltac:(lia)).
Qed.

Theorem all_calls d n (t:machine n) : 0 < d -> all_solver d t -> 2^d+3 <= n.
Proof.
  intros big ok.
  assert (lo : 2^d+2 <= n).
  { apply (@SparseConflictCost.lower d n t big). intros v wf dep.
    rewrite (ok v wf). exact (@threshold d v 1 wf (le_n _) ltac:(lia)). }
  destruct t as [b|n xs f];[lia|].
  destruct (Nat.eq_dec (val xs (input d)) 0) as [z|pos].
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
    pose proof (@second_paid d xs ys n f g big z eq ok). lia.
  - pose proof (@first_paid d xs n f big ltac:(lia) ok). lia.
Qed.

Print Assumptions charge.
Print Assumptions first_paid.
Print Assumptions second_paid.
Print Assumptions all_calls.
