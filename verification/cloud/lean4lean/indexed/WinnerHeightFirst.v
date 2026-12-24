(** Every correct two-round identification must query the entire
    support in the first batch. At optimal height this forces all
    ones on the declared coordinates. *)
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
From Joint Require Import WinnerHeight SupportWeight.
From Joint Require WinnerHeightBatch.

Definition answers qs v := map (fun xs => val xs v) qs.

Definition identifies_two d front (next:list nat -> list (list nat))
    (read:list nat -> list nat -> list nat -> nat) :=
  forall v, vlevel_wf d v ->
    let r := answers front v in
    forall xs, read r (answers (next r) v) xs = val xs v.

Lemma disabled d xs a b : code d xs <> repeat true d ->
  val xs (gate d a) = val xs (gate d b).
Proof.
  induction d as [|d ih];[now intros []|].
  cbn [code repeat gate vlevel_eval]. unfold vlevel_imax_nat.
  destruct (nth d xs 0);[reflexivity|].
  intro miss. rewrite ih;[reflexivity|]. intro eq. apply miss. now rewrite eq.
Qed.

Lemma opened xs z d h : 0 < h -> h <= val xs z ->
  (forall i, i < d -> nth i xs 0 = h) ->
  val xs (gate d z) = val xs z.
Proof.
  intros pos le. induction d as [|d ih];intro fill;[reflexivity|].
  cbn [gate vlevel_eval]. rewrite (fill d (Nat.lt_succ_diag_r _)),ih
    by (intros;apply fill;lia).
  unfold vlevel_imax_nat. destruct h;lia.
Qed.

Definition fixed d c := gate d (strat_numeral (S c)).
Definition changed d c :=
  gate d (VLMax (strat_numeral (S c)) (VLSucc (VLParam 0))).

Lemma legal d c : 0 < d -> vlevel_wf d (fixed d c) /\ vlevel_wf d (changed d c).
Proof.
  intro pos. split.
  - exact (proj2 (proj2 (formed (le_n d) (numeral d (S c))))).
  - unfold changed. exact (proj2 (proj2 (@formed d d _ (le_n _)
      (conj (numeral d (S c)) pos : vlevel_wf d (VLMax (strat_numeral (S c))
        (VLSucc (VLParam 0))))))).
Qed.

Lemma cheap d c xs : nth 0 xs 0 <= c ->
  val xs (fixed d c) = val xs (changed d c).
Proof.
  intro h. unfold fixed,changed. induction d as [|d ih].
  - cbn [gate vlevel_eval]. rewrite strat_numeral_eval. lia.
  - cbn [gate vlevel_eval]. now rewrite ih.
Qed.

Lemma separate d c : 0 < d ->
  val (repeat (S c) d) (fixed d c) <> val (repeat (S c) d) (changed d c).
Proof.
  intro pos. set (xs := repeat (S c) d).
  assert (fill : forall i, i < d -> nth i xs 0 = S c).
  { intros i lt. assert (b : i < length xs) by (unfold xs;now rewrite repeat_length).
    unfold xs in *. now rewrite (nth_indep _ _ (S c) b),nth_repeat. }
  unfold fixed,changed. rewrite !(@opened xs _ d (S c) (Nat.lt_0_succ _)) by
    (try exact fill;cbn [vlevel_eval];rewrite strat_numeral_eval;lia).
  all: cbn [vlevel_eval];rewrite strat_numeral_eval;try rewrite (fill 0 pos);lia.
Qed.

Lemma bounded_first qs : exists c, forall xs, In xs qs -> nth 0 xs 0 <= c.
Proof.
  induction qs as [|x rest [c all]];[exists 0;intros t []|].
  exists (Nat.max (nth 0 x 0) c). intros xs [<-|m];[lia|specialize (all xs m);lia].
Qed.

Theorem first_support d front next read : 0 < d ->
  identifies_two d front next read ->
  exists xs, In xs front /\ code d xs = repeat true d.
Proof.
  intros pos ok. set (p := fun xs =>
    if list_eq_dec Bool.bool_dec (code d xs) (repeat true d) then true else false).
  destruct (find p front) as [xs|] eqn:h.
  - apply find_some in h as [m yes]. exists xs. split;[exact m|].
    unfold p in yes. destruct (list_eq_dec _ _ _);congruence.
  - exfalso. set (r := answers front (gate d VLZero)).
    assert (quiet : forall z, answers front (gate d z) = r).
    { intro z. unfold answers,r. apply map_ext_in. intros xs m. apply disabled.
      pose proof (@find_none _ _ _ h xs m) as no. unfold p in no.
      destruct (list_eq_dec _ _ _);congruence. }
    destruct (bounded_first (next r)) as [c bound].
    assert (same : answers (next r) (fixed d c) = answers (next r) (changed d c)).
    { apply map_ext_in. intros xs m. apply cheap,bound,m. }
    destruct (legal c pos) as [wa wb]. apply (@separate d c pos).
    rewrite <- (ok _ wa),<- (ok _ wb). cbv zeta.
    assert (fa : answers front (fixed d c) = r) by apply quiet.
    assert (fb : answers front (changed d c) = r) by apply quiet.
    rewrite fa,fb,same.
    reflexivity.
Qed.

Print Assumptions disabled.
Print Assumptions opened.
Print Assumptions legal.
Print Assumptions cheap.
Print Assumptions separate.
Print Assumptions bounded_first.
Print Assumptions first_support.

Corollary no_fixed_list d qs (replay:list nat -> list nat -> nat) :
  0 < d -> ~ (forall v, vlevel_wf d v -> forall xs, replay (answers qs v) xs = val xs v).
Proof.
  intros pos ok.
  destruct (@first_support d [] (fun _ => qs) (fun _ => replay) pos
    (fun v w => ok v w)) as [z [[] _]].
Qed.

Lemma bits d xs : code d xs = repeat true d ->
  forall i, i < d -> 0 < nth i xs 0.
Proof.
  induction d as [|d ih];[intros;lia|]. cbn [code repeat].
  intro eq. injection eq as tick rest. apply Nat.ltb_lt in tick.
  intros i inside. destruct (Nat.eq_dec i d);[subst;assumption|]. apply ih;auto;lia.
Qed.

Theorem forced_ones d front next read : 0 < d ->
  identifies_two d front next read ->
  (forall v, vlevel_wf d v -> bounded (ceiling_at d (ones d v))
    (front ++ next (answers front v))) ->
  exists xs, In xs front /\ forall i, i < d -> nth i xs 0 = 1.
Proof.
  intros pos ok lim. destruct (first_support pos ok) as [xs [m mask]].
  exists xs. split;[exact m|]. intros i lt.
  pose proof (@bits d xs mask i lt) as hit.
  specialize (lim VLZero I). destruct d;[lia|].
  apply Forall_app in lim as [low _].
  assert (hi : Forall (fun x => x <= 1) xs) by
    (apply (proj1 (Forall_forall _ _) low);assumption).
  destruct (lt_dec i (length xs)) as [inside|outside].
  - exact (Nat.le_antisymm _ _ (proj1 (Forall_forall _ _) hi _ (nth_In xs 0 inside)) hit).
  - rewrite nth_overflow in hit by lia. lia.
Qed.

Print Assumptions no_fixed_list.
Print Assumptions bits.
Print Assumptions forced_ones.
