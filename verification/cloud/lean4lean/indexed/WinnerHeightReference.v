(** A fixed reference changes the role of adaptation. Its successful
    path can be computed from the reference alone. A single batch of
    queries is optimal simultaneously in length and coordinate size. *)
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
From Joint Require Import HiddenModel HiddenCount SupportLift SupportSurvey WinnerExact.
From Joint Require SupportMachine SupportSample.
From Joint Require Import WinnerHeight.

Fixpoint batch (qs:list (list nat)) e (ok:bool) : machine (length qs) :=
  match qs as rows return machine (length rows) with
  | [] => stop ok
  | xs::rest => query xs (fun y => batch rest e (ok && (val xs e =? y)))
  end.

Lemma fixed qs e v : forall b, transcript (batch qs e b) v = qs.
Proof. induction qs;intro b;[reflexivity|]. cbn [batch transcript]. now rewrite IHqs. Qed.

Lemma compare qs e v : forall b, run (batch qs e b) v = true <->
  b = true /\ forall xs, In xs qs -> val xs e = val xs v.
Proof.
  induction qs as [|a rest ih];intro b;[cbn;tauto|].
  cbn [batch run In]. rewrite ih,andb_true_iff,Nat.eqb_eq.
  split.
  - intros [[good here] later]. split;[exact good|]. intros ys [<-|m];auto.
  - intros [good all]. split;[split;[exact good|apply all;now left]|].
    intros ys m. apply all;now right.
Qed.

Definition single d n H := forall e, vlevel_wf d e ->
  exists t:machine n, WinnerExact.decides d t e /\
    bounded (H (ones d e)) (transcript t e) /\ forall v, transcript t v = transcript t e.

Definition adaptive d n H := forall e, vlevel_wf d e ->
  exists t:machine n, WinnerExact.decides d t e /\
    bounded (H (ones d e)) (transcript t e).

Lemma baseline d n c (t:machine n) : 0 < d ->
  WinnerExact.decides d t (strat_numeral c) -> ~ bounded c (transcript t (strat_numeral c)).
Proof.
  intros pos ok low.
  assert (yes : run t (strat_numeral c) = true) by (apply (ok _ (numeral d c));auto).
  assert (wf : vlevel_wf d (other c)) by (split;[apply numeral|exact pos]).
  assert (diff : run t (other c) <> run t (strat_numeral c)).
  { intro eq. apply (@shows c). apply (ok _ wf). now rewrite eq. }
  destruct (HiddenCount.separate diff) as [xs [inside clash]].
  apply clash. symmetry. apply hides. exact (proj1 (Forall_forall _ _) low _ inside).
Qed.

Lemma lower d n H : adaptive d n H ->
  WinnerExact.budget d <= n /\ forall c, ceiling_at d c <= H c.
Proof.
  intro all. split.
  - apply (proj1 (WinnerExact.optimum d n)). intros e wf.
    destruct (all _ wf) as [t [ok _]]. now exists t.
  - intro c. destruct d as [|d];[apply Nat.le_0_l|].
    destruct (all _ (numeral (S d) c)) as [t [ok low]].
    unfold ones in low. rewrite strat_numeral_eval in low. cbn [ceiling_at].
    destruct (le_lt_dec (S c) (H c));[assumption|]. exfalso.
    apply (baseline (Nat.lt_0_succ d) ok). eapply monotone;[|exact low]. lia.
Qed.

Theorem one_round d n H : adaptive d n H -> single d n H.
Proof.
  intros all e wf. destruct (all e wf) as [t [ok bound]].
  set (qs := transcript t e).
  assert (len : length qs = n) by apply HiddenCount.size.
  rewrite <-len. exists (batch qs e true).
  split.
  - intros v wv. rewrite compare. split.
    + intros [_ answers]. apply (ok _ wv).
      assert (yes : run t e = true) by (apply (ok _ wf);auto).
      destruct (run t v) eqn:eq;[reflexivity|].
      assert (diff : run t v <> run t e) by congruence.
      destruct (HiddenCount.separate diff) as [xs [inside clash]].
      exfalso. apply clash. now symmetry;apply answers.
    + intros same. split;auto.
  - rewrite fixed. split;[exact bound|]. intro. apply fixed.
Qed.

Lemma upper d n H : WinnerExact.budget d <= n ->
  (forall c, ceiling_at d c <= H c) -> adaptive d n H.
Proof.
  intros enough limits e wf.
  destruct (proj2 (optimal d n H) (conj enough limits)) as (A & p & replay & ok & lim).
  rewrite <- (WinnerHeight.count p e). exists (batch (questions p e) e true).
  split.
  - intros v wv. rewrite compare. split.
    + intros [_ same] xs. rewrite <- (ok _ wf),<- (ok _ wv),(locks same). reflexivity.
    + intro. split;auto.
  - rewrite fixed. apply lim,wf.
Qed.

Theorem optimal_reference d n H :
  single d n H <-> WinnerExact.budget d <= n /\ forall c, ceiling_at d c <= H c.
Proof.
  split.
  - intro all. apply lower. intros e we. destruct (all e we) as [t [ok [cap _]]]. now exists t.
  - intros [price limit]. apply one_round,upper;auto.
Qed.

Print Assumptions fixed.
Print Assumptions compare.
Print Assumptions baseline.
Print Assumptions lower.
Print Assumptions one_round.
Print Assumptions upper.
Print Assumptions optimal_reference.
