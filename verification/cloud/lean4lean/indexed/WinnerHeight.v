(** Price the largest coordinate on the actual transcript by the
    hidden level's value at the all-ones valuation. *)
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

Definition ceiling_at d c := match d with 0 => 0 | S _ => S c end.
Definition ones d e := val (repeat 1 d) e.
Definition bounded h := Forall (fun xs => Forall (fun x => x <= h) xs).

Fixpoint questions A n (p:plan A n) e :=
  match p with
  | finish _ => []
  | ask xs k => xs :: questions (k (val xs e)) e
  end.

Definition capped d A n (p:plan A n) H :=
  forall v, vlevel_wf d v -> bounded (H (ones d v)) (questions p v).

Lemma count A n (p:plan A n) e : length (questions p e) = n.
Proof. induction p;cbn;auto. Qed.

Lemma monotone a b qs : a <= b -> bounded a qs -> bounded b qs.
Proof.
  intros le bound. eapply Forall_impl;[|exact bound].
  intros xs small. eapply Forall_impl;[|exact small]. cbn;intros;lia.
Qed.

Lemma locks A n (p:plan A n) e v :
  (forall xs, In xs (questions p e) -> val xs e = val xs v) ->
  follow p e = follow p v.
Proof.
  induction p as [a|n xs k ih];[reflexivity|].
  cbn [questions follow]. intro all. rewrite <- (all xs (or_introl eq_refl)).
  apply ih. intros ys m. apply all;now right.
Qed.

Definition other c := VLMax (strat_numeral c) (VLParam 0).

Lemma numeral d c : vlevel_wf d (strat_numeral c).
Proof. exact (vlevel_wf_mono _ (Nat.le_0_l d) (strat_numeral_wf c)). Qed.

Lemma hides c xs : Forall (fun i => i <= c) xs -> val xs (strat_numeral c) = val xs (other c).
Proof.
  intro small. unfold other. cbn [vlevel_eval]. rewrite strat_numeral_eval.
  destruct xs;cbn [nth];inversion small;lia.
Qed.

Lemma shows c : val [S c] (strat_numeral c) <> val [S c] (other c).
Proof. unfold other. cbn [vlevel_eval nth]. rewrite strat_numeral_eval. lia. Qed.

Lemma conflict d A n (p:plan A n) replay c : 0 < d ->
  identifies d p replay -> ~ bounded c (questions p (strat_numeral c)).
Proof.
  intros pos ok small.
  assert (eq : follow p (strat_numeral c) = follow p (other c)).
  { apply locks. intros xs m. apply hides. exact (proj1 (Forall_forall _ _) small _ m). }
  assert (wet : vlevel_wf d (other c)) by (split;[apply numeral|exact pos]).
  apply (@shows c). rewrite <- (ok _ (numeral d c)),<- (ok _ wet),eq. reflexivity.
Qed.

Theorem necessary d A n (p:plan A n) replay H :
  identifies d p replay -> capped d p H -> forall c, ceiling_at d c <= H c.
Proof.
  intros ok lim c. destruct d as [|d];[apply Nat.le_0_l|]. cbn [ceiling_at].
  specialize (lim _ (numeral (S d) c)). unfold ones in lim. rewrite strat_numeral_eval in lim.
  destruct (le_lt_dec (S c) (H c));[assumption|].
  exfalso. apply (@conflict (S d) A n p replay c (Nat.lt_0_succ d) ok).
  eapply monotone;[|exact lim]. lia.
Qed.

Lemma low d s e i : In s (grid d 1) -> vlevel_wf d e ->
  Forall (fun x => x <= S (ones d e)) (boost d s i (val s e)).
Proof.
  intros m wf. apply Forall_forall. intros x hit. apply in_map_iff in hit as [j [<- inside]].
  apply in_seq in inside. pose proof (SupportSample.binary m (i:=j) ltac:(lia)).
  unfold ones. pose proof (SupportMachine.below m wf). destruct (Nat.eqb_spec i j);lia.
Qed.

Lemma collection_bound d s e ids A n : In s (grid d 1) -> vlevel_wf d e ->
  forall k:list (nat*nat) -> plan A n,
  (forall t, bounded (S (ones d e)) (questions (k t) e)) ->
  bounded (S (ones d e)) (questions (collect d s (val s e) ids k) e).
Proof.
  intros m wf. induction ids as [|i rest ih];intros k cont;[apply cont|].
  cbn [collect questions]. constructor;[apply low;auto|].
  apply ih. intro;apply cont.
Qed.

Lemma survey_bound d ss e A : incl ss (grid d 1) -> vlevel_wf d e ->
  forall k:list data -> A, bounded (S (ones d e)) (questions (survey d ss k) e).
Proof.
  intros sub wf. induction ss as [|s rest ih];intro k;[constructor|].
  pose proof (sub s (or_introl eq_refl)) as m.
  cbn [survey questions]. constructor.
  - eapply Forall_impl;[|exact (SupportMachine.small m)]. cbn. intros;lia.
  - apply collection_bound;auto. intro. apply ih. intros x hit. apply sub. now right.
Qed.

Theorem safe d : capped d (learn d) (ceiling_at d).
Proof.
  intros v wf. destruct d as [|d].
  - change (bounded 0 [[]]). repeat constructor.
  - apply survey_bound;[apply incl_refl|exact wf].
Qed.

Theorem optimal d n H :
  (exists A (p:plan A n) replay, identifies d p replay /\ capped d p H) <->
   WinnerExact.budget d <= n /\ forall c, ceiling_at d c <= H c.
Proof.
  split.
  - intros (A & p & replay & ok & lim). split.
    + exact (identify_lower ok).
    + exact (necessary ok lim).
  - intros [price height]. induction price as [|n le ih].
    + unfold WinnerExact.budget. rewrite <- SupportSurvey.budget.
      exists (list data),(learn d),(WinnerExact.evaluate d (grid d 1)). split.
      * intros v w xs. rewrite (correct w). apply reconstruction;[exact w|apply SupportSample.covered].
      * intros v w. exact (monotone (height _) (safe w)).
    + destruct ih as (A & p & replay & ok & lim).
      exists A,(ask [] (fun _ => p)),replay. split;[exact ok|].
      intros v w. cbn [questions]. constructor;[constructor|now apply lim].
Qed.

Print Assumptions count.
Print Assumptions monotone.
Print Assumptions locks.
Print Assumptions numeral.
Print Assumptions hides.
Print Assumptions shows.
Print Assumptions conflict.
Print Assumptions necessary.
Print Assumptions low.
Print Assumptions collection_bound.
Print Assumptions survey_bound.
Print Assumptions safe.
Print Assumptions optimal.
