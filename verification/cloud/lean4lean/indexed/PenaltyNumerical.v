(** Numerical equality at all finite ranks needs exactly one more
    query than total collapse, with or without a positive depth bound. *)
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
From Joint Require Import PenaltyRay PenaltyUpper PenaltyHeight PenaltyCut
  PenaltySpectrum PenaltyRank PenaltyMask PenaltyAdversary.
From Joint Require SparseConflictCost.

Definition measure d := query (ones d) (finite d).
Definition depth_solver d D n (t:machine n) :=
  forall v, vlevel_wf (arity d) v -> depth v <= D ->
    (run t v = true <-> numerical (world_at d v)).

Theorem measure_correct d : all_solver d (measure d).
Proof.
  intros v wf. cbn [measure run]. destruct (Nat.eq_dec (val (ones d) v) 0) as [z|pos].
  - assert (x : val [1] v = 0).
    { destruct (Nat.eq_dec (val [1] v) 0);[assumption|].
      pose proof (@start_pos d v wf ltac:(lia)). lia. }
    rewrite z,(all_ranks wf). cbn [finite run]. rewrite sweep_run,x. cbn [Nat.ltb andb].
    split;[discriminate|intros [bad _];lia].
  - rewrite (@finite_correct d (val (ones d) v) ltac:(lia) v wf).
    symmetry. exact (@sufficient d v _ wf (le_n _)).
Qed.

Lemma measure_cap d : ceiling_on d S (measure d).
Proof.
  intros v wf xs [<-|m] i.
  - destruct (lt_dec i (arity d)).
    + rewrite one_at by assumption. lia.
    + unfold ones. rewrite nth_overflow by (rewrite repeat_length;lia). lia.
  - exact (asks (finite_cap _ _) m i).
Qed.

Lemma wall_depth d b : depth (cutoff d b) = b /\ depth (enabled d b) = b.
Proof.
  assert (n : depth (strat_numeral b) = b) by (induction b;cbn;congruence).
  unfold enabled,cutoff,a. cbn [depth]. rewrite n,(proj2 (proj2 (proj2 (base d)))). lia.
Qed.

Lemma high_required d b n (t:machine n) : 0 < b ->
  (forall v, vlevel_wf (arity d) v -> depth v = b ->
    (run t v = true <-> numerical (world_at d v))) ->
  exists xs, In xs (transcript t (cutoff d b)) /\ b < nth 0 xs 0.
Proof.
  intros pos ok. destruct (walls d b) as [wf wp],(wall_depth d b) as [df dp].
  destruct (@finite_wall d b pos) as [no yes].
  assert (diff : run t (enabled d b) <> run t (cutoff d b)).
  { intro eq. apply no,(proj1 (@threshold d _ b wf pos ltac:(lia))).
    apply (proj1 (ok _ wf df)). rewrite <- eq. apply (proj2 (ok _ wp dp)).
    apply (all_ranks wp). pose proof (proj1 (PenaltyRay.ray wp) yes). unfold infinite. tauto. }
  destruct (HiddenCount.separate diff) as [xs [m ne]].
  exists xs. split;[assumption|]. unfold enabled,cutoff,a in ne.
  cbn [vlevel_eval] in ne. rewrite strat_numeral_eval in ne. lia.
Qed.

Lemma height d n (t:machine n) H : all_solver d t -> ceiling_on d H t ->
  forall c, S c <= H c.
Proof.
  intros ok bound [|c].
  - assert (diff : run t a <> run t VLZero).
    { assert (wf : vlevel_wf (arity d) a) by exact (Nat.lt_0_succ _).
      intro eq. assert (yes : run t a = true).
      { apply (proj2 (ok _ wf)), (all_ranks wf). split;[exact (le_n _)|].
        right. exact (proj1 (@zero_depth d a wf (le_n _)) eq_refl). }
      rewrite eq,(ok VLZero I),(all_ranks (d:=d) (v:=VLZero) I) in yes.
      exact (Nat.lt_irrefl 0 (proj1 yes)). }
    destruct (HiddenCount.separate diff) as [xs [m ne]].
    specialize (bound VLZero I xs m 0). change (nth 0 xs 0 <> 0) in ne.
    change (nth 0 xs 0 <= H 0) in bound. lia.
  - destruct (@high_required d (S c) n t ltac:(lia) (fun v wf _ => ok _ wf)) as [xs [m hi]].
    specialize (bound _ (proj1 (walls d (S c))) xs m 0).
    unfold cutoff in bound. cbn [vlevel_eval] in bound. rewrite strat_numeral_eval in bound.
    pose proof (line_small d 1) as le. change (val (ones d) (input d) <= 1) in le.
    rewrite Nat.max_l in bound by lia. lia.
Qed.

Theorem optimum d n H : 0 < d ->
  ((exists t:machine n, ceiling_on d H t /\ all_solver d t) <->
      2^d+3 <= n /\ forall c, S c <= H c).
Proof.
  intro big. split.
  - intros [t [cap ok]]. exact (conj (all_calls big ok) (height ok cap)).
  - intros [le hi]. rewrite <-SparseQueries.count in le.
    replace (length (words d)+3) with (S (S (S (length (words d))))) in le by lia.
    induction le as [|n le ih].
    + exists (measure d). split;[|apply measure_correct].
      intros v wf xs m i. exact (Nat.le_trans _ _ _ (@measure_cap d v wf xs m i) (hi _)).
    + destruct ih as [t [a' b]]. exists (query [] (fun _ => t)). split;[|exact b].
      intros v wf xs [<-|m] i;[destruct i;cbn;lia|exact (a' v wf xs m i)].
Qed.

Theorem known_optimum d D n h : 0 < d -> 0 < D ->
  ((exists t:machine n, limited h t /\ depth_solver d D t) <->
      2^d+2 <= n /\ S D <= h).
Proof.
  intros big pos. split.
  - intros [t [cap ok]]. split.
    + apply (@SparseConflictCost.lower d n t big). intros v wf dep.
      rewrite (ok _ wf ltac:(lia)). exact (@threshold d v 1 wf (le_n _) ltac:(lia)).
    + destruct (@high_required d D n t pos (fun v wf z => ok v wf (Nat.eq_le_incl _ _ z)))
        as [xs [m hi]]. pose proof (asks cap m 0). lia.
  - intros [le hi]. destruct (proj2 (@finite_optimal d (S D) n h big ltac:(lia))
      (conj le hi)) as [t [cap ok]].
    exists t. split;[assumption|]. intros v wf dep.
    now rewrite (@threshold d v D wf pos dep), (ok _ wf).
Qed.

Print Assumptions measure_correct.
Print Assumptions measure_cap.
Print Assumptions wall_depth.
Print Assumptions high_required.
Print Assumptions height.
Print Assumptions optimum.
Print Assumptions known_optimum.
