(** Three dormant motives indistinguishable at every level in isolation.
    The same constant-one rule makes the results finite, numerical
    only and total respectively. Even head preservation separates them. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum StratClosed Unbounded Numerical Escape
  ArrowReader JoinLevel LimitDecl MultiDecl MultiExample FlexDecl FlexLevel
  FlexBounds FlexSpectrum FlexProgram.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition extras (n:name) := if name_eqb n nameF then 0 else 1.
Definition guard := VLIMax (VLParam 1) a.
Definition third : entry := (nameG,guard).
Definition unlocked := [starter;third].
Definition test v : entry := (nameG,v).

Lemma single_valid v : vlevel_wf 2 v -> valid extras [test v].
Proof.
  intro w. split; [exact (proj1 (proj1 (proj2 cases)))|].
  intros n t [h|[]]. injection h as <- <-. exact w.
Qed.

Lemma joint_valid v : vlevel_wf 2 v -> valid extras [starter;test v].
Proof.
  intro w. split; [exact (proj1 (proj1 (proj2 (proj2 (proj2 cases)))))|].
  intros n t [h|[h|[]]]; injection h as <- <-; [exact I|exact w].
Qed.

Lemma zero_only v : vlevel_wf 2 v -> vlevel_eval [0;1] v = 0 ->
  forall W u, vlevel_wf W u ->
    (equal_selectors (world extras [test v]) W u <-> vlevel_equiv u VLZero).
Proof.
  intros w z W u wu. pose proof (single_valid w) as ok.
  assert (idle : ~ starts (peak extras [test v])).
  { unfold starts. change (~ (0 < Nat.max (vlevel_eval [0] (sample 1 v)) 0)).
    rewrite sample_eval. cbn [repeat]. lia. }
  rewrite (selector_spectrum (VEnvDeclsWF_to_VEnvWF (trace ok)) wu),
    <- (ceiling_some u 0).
  destruct (ceiling u) as [[|k]|].
  - split; [reflexivity|intros; exact (at_zero (VEnvDeclsWF_to_VEnvWF (trace ok)))].
  - split; [intro h;pose proof (idle_stop ok idle h); lia|discriminate].
  - split; [exact (fun h => False_rect _ (no_total ok (fun t => idle (proj1 t)) h))|discriminate].
Qed.

Theorem dormant W u : vlevel_wf W u ->
  (equal_selectors (world extras [shelf]) W u <-> vlevel_equiv u VLZero) /\
  (equal_selectors (world extras [booster]) W u <-> vlevel_equiv u VLZero) /\
  (equal_selectors (world extras [third]) W u <-> vlevel_equiv u VLZero).
Proof.
  intro w. split; [exact (@zero_only floor4 ltac:(cbn;repeat split;lia) eq_refl W u w)|].
  split; [exact (@zero_only delayed ltac:(cbn;repeat split;lia) eq_refl W u w)
         |exact (@zero_only guard ltac:(cbn;repeat split;lia) eq_refl W u w)].
Qed.

Lemma side v : vlevel_wf 2 v ->
  release extras [starter;test v] <-> free 1 v.
Proof.
  intro w. split.
  - intros [n [t [[e|[e|[]]] f]]]; injection e as <- <-; [discriminate|exact f].
  - intro f. exists nameG,v. split; [now right; left|exact f].
Qed.

Theorem unlocked_history :
  VEnvDeclsWF [VDInduct (block extras unlocked)] (world extras unlocked) /\
  collapsed (world extras unlocked) /\ HeadPreserves (world extras unlocked) /\
  ~ DefEqInjectivity (world extras unlocked).
Proof.
  assert (w : vlevel_wf 2 guard) by (cbn;lia).
  pose proof (joint_valid w) as ok.
  assert (start : starts (peak extras unlocked)) by exact (le_n 1).
  assert (rel : release extras unlocked) by (apply (proj2 (side w)); reflexivity).
  destruct (preservation ok start) as [bad [good _]].
  exact (conj (trace ok) (conj (activation ok (conj start rel)) (conj (proj2 good rel) bad))).
Qed.

Theorem three_outcomes :
  (forall j, at_number (world extras capped) j <-> j <= 4) /\
  numerical (world extras both) /\ ~ collapsed (world extras both) /\
  ~ HeadPreserves (world extras both) /\
  collapsed (world extras unlocked).
Proof.
  assert (f : vlevel_wf 2 floor4) by (cbn;lia).
  assert (d : vlevel_wf 2 delayed) by (cbn;lia).
  pose proof (joint_valid f) as small.
  pose proof (joint_valid d) as big.
  assert (stop : ~ total extras capped).
  { intros [_ h]. discriminate (proj1 (side f) h). }
  assert (no : ~ release extras both).
  { intro h. discriminate (proj1 (side d) h). }
  split.
  - intro j. rewrite (ordinary small j stop).
    change ((j <=? 4) = true <-> j <= 4). apply Nat.leb_le.
  - split.
    + apply (proj2 (numerical_iff big)). right. split; [exact (le_n 1)|now exists 0].
    + split; [apply (no_total big); intros [_ h]; contradiction|].
      split; [|exact (proj1 (proj2 unlocked_history))].
      intro h. exact (no (proj1 (proj1 (proj2 (preservation big (le_n 1)))) h)).
Qed.

Theorem two_necessary ss : incl ss unlocked -> length ss <= 1 ->
  valid extras ss -> ~ collapsed (world extras ss).
Proof.
  intros sub size ok. apply (no_total ok).
  destruct ss as [|r [|q rest]]; [intros [bad _];inversion bad| |cbn in size;lia].
  destruct (sub r (or_introl eq_refl)) as [<-|[<-|[]]].
  - intros [_ [n [v [[e|[]] f]]]]. injection e as <- <-. discriminate.
  - intros [bad _]. inversion bad.
Qed.

Print Assumptions single_valid.
Print Assumptions joint_valid.
Print Assumptions zero_only.
Print Assumptions dormant.
Print Assumptions side.
Print Assumptions unlocked_history.
Print Assumptions three_outcomes.
Print Assumptions two_necessary.
