(** The worst height is already forced on a negative transcript.
    Its all-ones answer is exact, not merely bounded from above. *)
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
From Joint Require Import PenaltyRay PenaltyUpper.

Fixpoint lift_input d D :=
  match D with
  | 0 => input d
  | S k => VLSucc (lift_input d k)
  end.
Definition floor d D := VLMax (VLSucc VLZero) (lift_input d D).
Definition pass d D := VLMax (floor d D) (VLIMax a (pos 0)).

Lemma lifted d D :
  vlevel_wf (arity d) (lift_input d D) /\ depth (lift_input d D) = D /\
  forall xs, val xs (lift_input d D) = val xs (input d) + D.
Proof.
  induction D as [|D [wf [dep value]]].
  - exact (conj (input_wf d) (conj (proj2 (proj2 (proj2 (base d))))
       (fun xs => eq_sym (Nat.add_0_r _)))).
  - cbn [lift_input depth vlevel_wf vlevel_eval]. split;[exact wf|].
    split;[now rewrite dep|]. intro xs. rewrite value. lia.
Qed.

Lemma formation d D : 0 < d ->
  vlevel_wf (arity d) (floor d D) /\ depth (floor d D) = Nat.max 1 D /\
  vlevel_wf (arity d) (pass d D) /\ depth (pass d D) = Nat.max 1 D.
Proof.
  intro big. destruct (lifted d D) as [wf [dep _]].
  unfold pass,floor,a,pos. cbn [depth vlevel_wf]. rewrite dep.
  unfold arity in *. repeat split;auto;lia.
Qed.

Lemma report d D : 0 < d -> val (ones d) (floor d D) = S D.
Proof.
  intro big. pose proof (@small _ (ones d) (input d) 1 (input_wf d)
    ltac:(intros i lt;now rewrite one_at by assumption)) as le.
  rewrite (proj2 (proj2 (proj2 (base d)))) in le.
  pose proof (proj1 (@slots d 0 (ones d) big)) as high.
  change (nth 1 (ones d) 0 <= val (ones d) (input d)) in high.
  rewrite one_at in high by (unfold arity;lia).
  unfold floor. cbn [vlevel_eval]. rewrite (proj2 (proj2 (lifted d D))). lia.
Qed.

Lemma distinction d D : 0 < d ->
  ~collapsed (world_at d (floor d D)) /\ collapsed (world_at d (pass d D)).
Proof.
  intro big. destruct (@formation d D big) as [wf [_ [ok _]]].
  rewrite (PenaltyRay.ray wf),(PenaltyRay.ray ok). split.
  - intros [_ [w [_ go]]]. specialize (go (S (S D))).
    unfold floor in go. cbn [vlevel_eval] in go. rewrite (proj2 (proj2 (lifted d D))) in go.
    pose proof (@cheap d (bits w) (S (S D)) d (le_n _)). lia.
  - split;[unfold pass,floor;cbn [vlevel_eval];lia|].
    exists (repeat true d). split;[apply lengths,repeat_length|]. intro t.
    unfold pass. cbn [vlevel_eval]. eapply Nat.le_trans;[|apply Nat.le_max_r].
    destruct d;[lia|]. change (t <= Nat.max t 1). lia.
Qed.

Lemma obscured d D xs : 0 < d -> val xs (pass d D) <> val xs (floor d D) ->
  S D < nth 0 xs 0.
Proof.
  intro big. pose proof (proj1 (@slots d 0 xs big)) as le.
  unfold pass,floor. cbn [vlevel_eval]. rewrite (proj2 (proj2 (lifted d D))).
  unfold vlevel_imax_nat. destruct (val xs (pos 0));[lia|]. unfold a. cbn [vlevel_eval]. lia.
Qed.

Lemma separate_floor d D n (t:machine n) : 0 < d ->
  (run t (floor d D) = true <-> collapsed (world_at d (floor d D))) ->
  (run t (pass d D) = true <-> collapsed (world_at d (pass d D))) ->
  exists xs, In xs (transcript t (floor d D)) /\ S D < nth 0 xs 0.
Proof.
  intros big no yes. destruct (@distinction d D big) as [fail ok].
  assert (diff : run t (pass d D) <> run t (floor d D)).
  { intro eq. apply fail,no. rewrite <- eq. now apply yes. }
  destruct (HiddenCount.separate diff) as [xs [m ne]].
  exists xs. split;[assumption|exact (@obscured d D xs big ne)].
Qed.

Lemma separate_zero d n (t:machine n) : bounded d 0 t ->
  exists xs, In xs (transcript t VLZero) /\ 0 < nth 0 xs 0.
Proof.
  intro ok. assert (diff : run t a <> run t VLZero).
  { assert (wf : vlevel_wf (arity d) a) by exact (Nat.lt_0_succ _).
    intro eq. assert (yes : run t a = true).
    { apply (proj2 (ok _ wf (le_n _))), (proj1 (@zero_depth d a wf (le_n _))). reflexivity. }
    rewrite eq in yes. apply (proj1 (ok VLZero I (le_n _))) in yes.
    apply (proj2 (@zero_depth d VLZero I (le_n _))) in yes. discriminate. }
  destruct (HiddenCount.separate diff) as [xs [m ne]].
  exists xs. split;[assumption|]. change (nth 0 xs 0 <> 0) in ne. lia.
Qed.

Theorem pointwise d n (t:machine n) H : 0 < d -> uniform d t -> ceiling_on d H t ->
  forall c, S c <= H c.
Proof.
  intros big ok bound [|D].
  - destruct (@separate_zero d n t (fun v wf _ => ok v wf)) as [xs [m hi]].
    exact (Nat.le_trans _ _ _ hi (bound VLZero I xs m 0)).
  - destruct (@formation d D big) as [wf [_ [wp _]]].
    destruct (@separate_floor d D n t big (ok _ wf) (ok _ wp)) as [xs [m hi]].
    specialize (bound _ wf xs m 0). rewrite (@report d D big) in bound. lia.
Qed.

Print Assumptions lifted.
Print Assumptions formation.
Print Assumptions report.
Print Assumptions distinction.
Print Assumptions obscured.
Print Assumptions separate_floor.
Print Assumptions separate_zero.
Print Assumptions pointwise.
