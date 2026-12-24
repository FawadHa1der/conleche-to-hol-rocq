(** One diagonal, one start test and a full sweep decide any
    desired rank above one. No depth promise or adaptivity needed. *)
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
From Joint Require Import PenaltyRay PenaltyUpper PenaltyCut PenaltySpectrum.
From Joint Require SparseConflictCost.

Definition solves_rank d k n (t:machine n) :=
  forall v, vlevel_wf (arity d) v -> (run t v = true <-> at_number (world_at d v) k).

Lemma active_word d b w v : vlevel_wf (arity d) v -> 0 < b ->
  val (line d b) v <= b -> b < val (encode d (bits w) (S b)) v -> carries d w v.
Proof.
  intros wf pos low hit [|s];[lia|]. pose proof (@unit d w v wf).
  pose proof (@upward d v b wf pos).
  apply (proj2 (@responsive (SharedCNF.values d (bits w)) v (S b) (S s)
                 ltac:(lia) ltac:(lia))). unfold encode in *. lia.
Qed.

Definition finite d b :=
  query [1] (fun x => query (line d b) (fun y =>
    sweep d b (words d) (0 <? x) (b <? y))).

Theorem finite_correct d b : 0 < b -> solves_rank d (S b) (finite d b).
Proof.
  intros pos v wf. rewrite (@successor d v b wf pos). cbn [finite run].
  rewrite sweep_run,andb_true_iff,orb_true_iff,!Nat.ltb_lt,existsb_exists.
  setoid_rewrite Nat.ltb_lt. destruct (lt_dec b (val (line d b) v));[tauto|].
  split.
  - intros [start [bad|[w [m hit]]]];[contradiction|]. split;[exact start|].
    right. exists w. split;[exact m|exact (@active_word d b w v wf pos ltac:(lia) hit)].
  - intros [start [bad|[w [m go]]]];[contradiction|]. split;[exact start|].
    right. exists w. split;[exact m|apply go].
Qed.

Lemma finite_cap d b : limited (S b) (finite d b).
Proof.
  split;[constructor;[lia|constructor]|]. intro x. split;[|intro y;apply sweep_limit].
  apply Forall_forall. intros z m. apply repeat_spec in m. lia.
Qed.

Lemma persistent_rank d v k : vlevel_wf (arity d) v -> depth v = 1 -> 2 <= k ->
  (at_number (world_at d v) k <-> rank_two (world_at d v)).
Proof.
  intros wf dep hi. unfold rank_two,world_at. pose proof (installation wf) as ok.
  rewrite !(rank_exact ok). split;[intros all b lt;apply all;lia|].
  intros two [|b] lt;[apply two;lia|].
  destruct (two 1 (le_n _)) as (n & y & xs & [eq|[]] & hit). injection eq as <- <-.
  exists nameF,v,(map (raise b) xs). split;[now left|].
  exact (@leap_raise (input d) v 1 xs b ltac:(lia) hit).
Qed.

Lemma finite_calls d k n (t:machine n) : 0 < d -> 2 <= k ->
  solves_rank d k t -> 2^d+2 <= n.
Proof.
  intros big hi ok. apply (@SparseConflictCost.lower d n t big).
  intros v wf dep. rewrite (ok v wf). now apply persistent_rank.
Qed.

Definition cutoff d b := VLMax (strat_numeral b) (input d).
Definition enabled d b := VLMax (cutoff d b) a.

Lemma walls d b : vlevel_wf (arity d) (cutoff d b) /\ vlevel_wf (arity d) (enabled d b).
Proof.
  assert (wf : vlevel_wf (arity d) (cutoff d b))
    by exact (conj (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf b)) (input_wf d)).
  exact (conj wf (conj wf (Nat.lt_0_succ _))).
Qed.

Lemma finite_wall d b : 0 < b ->
  ~at_number (world_at d (cutoff d b)) (S b) /\ collapsed (world_at d (enabled d b)).
Proof.
  intro pos. destruct (walls d b) as [wf wp]. split.
  - intro hit. destruct (proj1 (rank_exact (installation wf) _) hit b (le_n _))
      as (n & y & xs & [eq|[]] & lo & hi). injection eq as <- <-.
    unfold cutoff in hi. cbn [vlevel_eval] in hi. rewrite strat_numeral_eval in hi. lia.
  - apply (PenaltyRay.ray wp). split.
    + unfold enabled. cbn [vlevel_eval]. exact (Nat.le_max_r _ 1).
    + exists (repeat true d). split;[apply lengths,repeat_length|].
      intro t. exact (Nat.le_max_r _ t).
Qed.

Lemma finite_height d b n h (t:machine n) : 0 < b ->
  solves_rank d (S b) t -> limited h t -> S b <= h.
Proof.
  intros pos ok cap. destruct (walls d b) as [wf wp].
  destruct (@finite_wall d b pos) as [no yes].
  assert (diff : run t (enabled d b) <> run t (cutoff d b)).
  { intro eq. apply no, (proj1 (ok _ wf)). rewrite <- eq.
    apply (proj2 (ok _ wp)),(spectrum _ wp).
    pose proof (proj1 (PenaltyRay.ray wp) yes). unfold infinite. tauto. }
  destruct (HiddenCount.separate diff) as [xs [m ne]].
  pose proof (asks cap m 0). unfold enabled,cutoff,a in ne.
  cbn [vlevel_eval] in ne. rewrite strat_numeral_eval in ne. lia.
Qed.

Theorem finite_optimal d k n h : 0 < d -> 2 <= k ->
  ((exists t:machine n, limited h t /\ solves_rank d k t) <-> 2^d+2 <= n /\ k <= h).
Proof.
  intros big hi. destruct k as [|b];[lia|]. split.
  - intros [t [cap ok]]. exact (conj (finite_calls big hi ok)
      (@finite_height d b n h t ltac:(lia) ok cap)).
  - intros [le ht]. rewrite <-SparseQueries.count in le.
    replace (length (words d)+2) with (S (S (length (words d)))) in le by lia.
    induction le as [|n le ih].
    + exists (finite d b). split;[exact (weaken ht (finite_cap _ _))|apply finite_correct;lia].
    + destruct ih as [t [a' ok]]. exists (query [] (fun _ => t)).
      split;[split;[constructor|auto]|exact ok].
Qed.

Print Assumptions active_word.
Print Assumptions finite_correct.
Print Assumptions finite_cap.
Print Assumptions persistent_rank.
Print Assumptions finite_calls.
Print Assumptions walls.
Print Assumptions finite_wall.
Print Assumptions finite_height.
Print Assumptions finite_optimal.
