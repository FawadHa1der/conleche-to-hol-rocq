(** Even deciding equivalence to a particular public expression can
    require the entire cost of identifying an unknown universe level. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.
From Joint Require Import WinnerLower.
From Joint Require Import WinnerFloor.
From Joint Require SupportJoint SupportSurvey.

Definition labels d := flat_map pairs (map (cons true) (words d)).
Definition budget d := 2^d + d*2^(d-1).

Lemma number d : length (labels d) = budget d.
Proof.
  unfold labels,budget. rewrite WinnerCount.extend,SparseQueries.count.
  fold (pool d). rewrite WinnerCount.count. lia.
Qed.

Lemma distinct d : NoDup (labels d).
Proof.
  unfold labels. generalize (SparseQueries.prepend true (SparseQueries.distinct d)).
  generalize (map (cons true) (words d)). intros ws nd.
  induction nd as [|w l free nd ih];[constructor|].
  cbn [flat_map]. apply NoDup_app;[apply WinnerCount.unique|assumption|].
  intros [r i] a b. apply member in a as [-> _]. apply found in b. tauto.
Qed.

Lemma witness d w i : In (w,i) (labels d) ->
  exists xs, val xs (drop d w i) <> val xs (fixed d).
Proof.
  unfold labels. rewrite found,in_map_iff. intros [[r [<- m]] hits].
  apply lengths in m. subst d. cbn [positions In] in hits.
  destruct hits as [<-|mem];[apply focus_constant|now apply focus_slot].
Qed.

Theorem lower d n (t:machine n) :
  (forall v, vlevel_wf d v -> (run t v = true <-> forall xs, val xs (fixed d) = val xs v)) ->
  budget d <= n.
Proof.
  intro ok. rewrite <-number, <- (HiddenCount.size t (fixed d)).
  apply (@pack _ _ (fun p xs => val xs (drop d (fst p) (snd p)) <> val xs (fixed d))).
  - apply distinct.
  - intros [w i] [r j] xs _ _ a b. apply reveal in a as [e x], b as [f y].
    cbn [fst snd] in *. rewrite <-e,<-f. f_equal. exact (@WinnerLower.unique (S d) i j _ x y).
  - intros [w i] mem. apply HiddenCount.separate.
    assert (yes : run t (fixed d) = true) by (apply (ok _ (wf d _));auto).
    destruct (witness mem) as [xs diff]. intro same. apply diff. symmetry.
    apply (ok _ (wf d _)). exact (eq_trans same yes).
Qed.

Definition decides d n (t:machine n) e :=
  forall v, vlevel_wf d v -> (run t v = true <-> forall xs, val xs e = val xs v).

Theorem upper d e : vlevel_wf d e -> exists t:machine (budget d), decides d t e.
Proof.
  intro we. unfold budget. rewrite <-SupportSurvey.budget.
  exists (SupportJoint.compare d e). intros v wv. exact (SupportJoint.decision we wv).
Qed.

Theorem optimum d n :
  (forall e, vlevel_wf d e -> exists t:machine n, decides d t e) <-> budget d <= n.
Proof.
  split.
  - intro all. destruct (all _ (wf d (reference (S d)))) as [t hit]. exact (lower hit).
  - intros enough e we. induction enough as [|n _ ih].
    + exact (upper we).
    + destruct ih as [t ok]. exists (query [] (fun _ => t)). exact ok.
Qed.

Print Assumptions number.
Print Assumptions distinct.
Print Assumptions witness.
Print Assumptions lower.
Print Assumptions upper.
Print Assumptions optimum.

(** Any transcript from which all numerical answers can be recovered
    suffices for comparing with the fixed reference, by replaying the
    finite survey. No decidable equality on the transcript is needed. *)
Definition identifies d A n (p:SupportSurvey.plan A n) (replay:A -> list nat -> nat) :=
  forall v, vlevel_wf d v -> forall xs, replay (SupportSurvey.follow p v) xs = val xs v.

Fixpoint simulate A n (t:machine n) (replay:A -> list nat -> nat) x :=
  match t with
  | stop b => b
  | query xs k => simulate (k (replay x xs)) replay x
  end.

Lemma simulate_correct A n (t:machine n) (replay:A -> list nat -> nat) v x :
  (forall xs, replay x xs = val xs v) -> simulate t replay x = run t v.
Proof.
  intro ok. induction t as [b|n xs k ih];[reflexivity|].
  cbn [run simulate]. rewrite ok. apply ih.
Qed.

Theorem identify_lower d A n (p:SupportSurvey.plan A n) replay :
  identifies d p replay -> budget d <= n.
Proof.
  intro ok. set (t := SupportJoint.compare d (fixed d)).
  apply (@lower d n (SupportSurvey.decide p (simulate t replay))).
  intros v hv. rewrite SupportSurvey.decides, (@simulate_correct A _ t replay v _ (ok v hv)).
  apply SupportJoint.decision;[apply wf|exact hv].
Qed.

Print Assumptions simulate_correct.
Print Assumptions identify_lower.

From Joint Require SupportCost SupportSample SupportLift.

Definition fits d s xs := forallb (fun i => nth i s 0 =? Nat.min 1 (nth i xs 0)) (seq 0 d).

Lemma fits_iff d s xs : fits d s xs = true <-> SupportCost.face d s xs.
Proof.
  unfold fits,SupportCost.face. rewrite forallb_forall. split.
  - intros h i hi. apply Nat.eqb_eq,h,in_seq. lia.
  - intros h i hi. apply in_seq in hi. apply Nat.eqb_eq,h. lia.
Qed.

Fixpoint evaluate d ss (rs:list SupportLift.data) xs :=
  match ss,rs with
  | s::rest,r::tail => if fits d s xs then SupportLift.evaluate xs r
                        else evaluate d rest tail xs
  | _,_ => 0
  end.

Lemma reconstruction d ss v xs : vlevel_wf d v ->
  (exists s, In s ss /\ SupportCost.face d s xs) ->
  evaluate d ss (SupportSurvey.table d ss v) xs = val xs v.
Proof.
  intro wf. induction ss as [|s ss ih];[intros [a [[] _]]|].
  cbn [SupportSurvey.table map evaluate].
  destruct (fits d s xs) eqn:h.
  - intro. apply SupportLift.replay;[now apply fits_iff|exact wf].
  - intros [a [[<-|m] good]].
    + apply fits_iff in good. congruence.
    + apply ih. now exists a.
Qed.

Theorem identify_upper d :
  exists p:SupportSurvey.plan (list SupportLift.data) (budget d),
    identifies d p (evaluate d (grid d 1)).
Proof.
  unfold budget. rewrite <-SupportSurvey.budget. exists (SupportSurvey.learn d).
  intros v w xs. rewrite (SupportSurvey.correct w).
  apply reconstruction;[exact w|apply SupportSample.covered].
Qed.

Print Assumptions fits_iff.
Print Assumptions reconstruction.
Print Assumptions identify_upper.
