(** One fixed constant-free judgment, after adding at most two
    fresh recursors, detects every difference in the full profile. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratClosed Spectrum Escape Unbounded LimitDecl
  MultiDecl FlexDecl SharedDecl SharedLevel SharedSearch SharedSpectrum SharedContext.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition test E := VHasType E 1 [] generic strat_bottom.
Definition stable J K rs ss k := forall L ts,
  length ts <= k -> keeps J L rs -> keeps J L ss ->
  valid L K (ts ++ rs) -> valid L K (ts ++ ss) ->
  (test (world L K (ts ++ rs)) <-> test (world L K (ts ++ ss))).

Lemma generic_test J K rs : valid J K rs ->
  (test (world J K rs) <-> equal_selectors (world J K rs) 1 a).
Proof.
  intro r. pose proof (VEnvDeclsWF_to_VEnvWF (trace r)) as wf.
  unfold test. rewrite (bottom_sort_test wf),(@selector_spectrum _ 1 a wf (le_n 1)).
  reflexivity.
Qed.

Lemma stable_all J K rs ss k : profile J rs ss -> stable J K rs ss k.
Proof.
  intros p L ts _ a b l r. rewrite (generic_test l),(generic_test r).
  exact (@SharedContext.extend J K rs ss p L ts a b l r 1 LimitDecl.a (le_n 1)).
Qed.

Definition add_at (J:ranks) d b : ranks :=
  fun n => if name_eqb n d then strat_numeral (S b) else J n.

Lemma keep_at J d b rs : unused d rs -> keeps J (add_at J d b) rs.
Proof.
  intros no n v m. unfold add_at. destruct (name_eqb n d) eqn:e;[|reflexivity].
  apply name_eqb_eq in e. subst n. exfalso. apply no. right;right;right.
  exact (in_map fst _ _ m).
Qed.

Lemma add_ok J K d b rs : valid J K rs -> unused d rs ->
  valid (add_at J d b) K ((d,a)::rs).
Proof.
  intros ok free. split;[exact (proj1 (@probe_ok J K rs d a ok free (le_n 1)))|].
  intros n v [e|m].
  - injection e as <- <-. unfold add_at. rewrite name_eqb_refl.
    exact (conj (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf _))
      (Nat.lt_0_succ _)).
  - rewrite (keep_at J b free m). exact (proj2 ok n v m).
Qed.

Definition extra (c d:name) b := [(d,a);(c,strat_numeral b)].

Section Probe.
Context {J:ranks} {K:width} {rs:list entry} {c d:name} {b:nat}
  (ok:valid J K rs) (f:unused c rs) (g:unused d ((c,strat_numeral b)::rs)).
Let L := add_at (assign J c) d b.

Lemma expanded : valid L K (extra c d b ++ rs).
Proof.
  exact (add_ok b (probe_ok ok f (vlevel_wf_mono _ (Nat.le_0_l 1) (strat_numeral_wf b))) g).
Qed.

Lemma unchanged : keeps J L rs.
Proof.
  intros n v m. unfold L. rewrite (keep_at (assign J c) b g (or_intror m)).
  exact (keep_old J f m).
Qed.

Lemma crossing : test (world L K (extra c d b ++ rs)) <-> crosses J rs b.
Proof.
  unfold test. rewrite (bottom_sort_test (VEnvDeclsWF_to_VEnvWF (trace expanded))),
    (total expanded).
  assert (p : L d = strat_numeral (S b)) by (unfold L,add_at;now rewrite name_eqb_refl).
  assert (q : L c = a).
  { unfold L. rewrite (keep_at (assign J c) b g (or_introl eq_refl)).
    unfold assign. now rewrite name_eqb_refl. }
  split.
  - intros [all _]. specialize (all b). unfold crosses in all.
    apply (added _ _ unchanged) in all as [new|old];[|exact old].
    destruct new as [n [v [xs [[e|[e|[]]] [lo hi]]]]];injection e as <- <-.
    + rewrite p,strat_numeral_eval in lo. lia.
    + rewrite strat_numeral_eval in hi. lia.
  - intro h. split.
    + intro i. unfold crosses. apply (added _ _ unchanged).
      destruct (Nat.lt_trichotomy i b) as [le|[->|lt]]; [left|now right|left].
      * exists c,(strat_numeral b),[]. split;[now right;left|].
        unfold leap. rewrite q,strat_numeral_eval. cbn. lia.
      * exists d,a,[S i]. split;[now left|]. unfold leap. rewrite p,strat_numeral_eval.
        exact (conj lt (le_n _)).
    + exists d,a,[S (S b)]. split; [now left|].
      unfold gap. rewrite p,strat_numeral_eval. cbn. lia.
Qed.
End Probe.

Theorem two_exact J K rs ss : valid J K rs -> valid J K ss ->
  (stable J K rs ss 2 <-> profile J rs ss).
Proof.
  intros r s. split;[|apply stable_all]. intro h.
  destruct (fresh rs ss) as [c [f g]]. split.
  - intro b. destruct (fresh ((c,strat_numeral b)::rs) ((c,strat_numeral b)::ss))
      as [d [x y]].
    rewrite <- (crossing r f x), <- (crossing s g y).
    exact (h _ (extra c d b) (le_n 2) (@unchanged J rs c d b f x) (@unchanged J ss c d b g y) (expanded r f x) (expanded s g y)).
  - pose proof (@probe_ok J K rs c (VLSucc a) r f (le_n 1)) as l.
    pose proof (@probe_ok J K ss c (VLSucc a) s g (le_n 1)) as t.
    rewrite <- (open_probe r f), <- (open_probe s g), <- (generic_test l), <- (generic_test t).
    exact (h _ [(c,VLSucc a)] (Nat.le_succ_diag_r 1) (keep_old J f) (keep_old J g) l t).
Qed.

Print Assumptions generic_test.
Print Assumptions stable_all.
Print Assumptions keep_at.
Print Assumptions add_ok.
Print Assumptions expanded.
Print Assumptions unchanged.
Print Assumptions crossing.
Print Assumptions two_exact.
