(** Exactly what the fixed judgment can see after one extension.
    The input arity is K n + 1. A single spare binary recursor suffices. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel EnvDeclTheory.
From Joint Require Import StratChain StratClosed Spectrum Escape Unbounded LimitDecl
  MultiDecl FlexDecl SharedDecl SharedLevel SharedSearch SharedSpectrum SharedContext
  CutViewContext.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition summary J rs u v :=
  (forall b, (exists xs, leap u v b xs) \/ crosses J rs b) /\
  ((exists xs, gap u v xs) \/ escapes J rs).

Definition pick (J:ranks) c u : ranks := fun n => if name_eqb n c then u else J n.

Lemma old J c rs u : unused c rs -> keeps J (pick J c u) rs.
Proof.
  intros free n v m. unfold pick. destruct (name_eqb n c) eqn:e;[|reflexivity].
  apply name_eqb_eq in e. subst n. apply False_ind,free. right;right;right.
  exact (in_map fst _ _ m).
Qed.

Lemma row_ok J K rs c u v : valid J K rs -> unused c rs ->
  vlevel_wf (S (K c)) u -> vlevel_wf (S (K c)) v ->
  valid (pick J c u) K ([(c,v)] ++ rs).
Proof.
  intros ok free x y. split.
  - exact (proj1 (@probe_ok J K rs c a ok free (le_n 1))).
  - intros n w [e|m].
    + injection e as <- <-. unfold pick. now rewrite name_eqb_refl.
    + rewrite (old J u free m). exact (proj2 ok _ _ m).
Qed.

Lemma single_row (L:ranks) c v p :
  witness L [(c,v)] p <-> exists xs, p (L c) v xs.
Proof.
  split.
  - intros [n [w [xs [[e|[]] h]]]]. injection e as <- <-. eauto.
  - intros [xs h]. exists c,v,xs. auto using in_eq.
Qed.

Lemma result J L K rs c v :
  keeps J L rs -> valid L K ([(c,v)] ++ rs) ->
  (test (world L K ([(c,v)] ++ rs)) <-> summary J rs (L c) v).
Proof.
  intros keep ok. unfold test,summary.
  rewrite (bottom_sort_test (VEnvDeclsWF_to_VEnvWF (trace ok))),(total ok).
  unfold crosses,escapes. rewrite (added _ _ keep),single_row.
  split;intros [h e];split;try assumption;intro b;specialize (h b).
  - now rewrite (added _ _ keep),single_row in h.
  - now rewrite (added _ _ keep),single_row.
Qed.

Section Test.
Context {J:ranks} {K:width} {rs ss:list entry}
  (r:valid J K rs) (s:valid J K ss) (h:stable J K rs ss 1).

Lemma query c u v : unused c rs -> unused c ss ->
  vlevel_wf (S (K c)) u -> vlevel_wf (S (K c)) v ->
  (summary J rs u v <-> summary J ss u v).
Proof.
  intros f g x y.
  pose proof (@h _ [(c,v)] (le_n 1) (old J u f) (old J u g)
    (row_ok r f x y) (row_ok s g x y)) as q.
  rewrite (result (old J u f) (row_ok r f x y)), (result (old J u g) (row_ok s g x y)) in q.
  unfold pick in q. now rewrite name_eqb_refl in q.
Qed.

Lemma flag : escapes J rs <-> escapes J ss.
Proof.
  destruct (fresh rs ss) as [c [f g]].
  pose proof (@probe_ok J K rs c (VLSucc a) r f (le_n 1)) as l.
  pose proof (@probe_ok J K ss c (VLSucc a) s g (le_n 1)) as t.
  rewrite <- (open_probe r f), <- (open_probe s g), <- (generic_test l), <- (generic_test t).
  exact (@h _ [(c,VLSucc a)] (le_n 1) (keep_old J f) (keep_old J g) l t).
Qed.
End Test.

(** The off branch covers all cuts below b. Activating the guard
    raises the input to at least b+1 and enables the upper tail. *)
Definition low b y := VLIMax (strat_numeral (S b)) y.
Definition high b y x := VLMax (strat_numeral b) (VLIMax x y).

Lemma read_pair b y x xs : let i := vlevel_eval xs y in
  (vlevel_eval xs (low b y), vlevel_eval xs (high b y x)) =
  match i with
  | 0 => (0,b)
  | S _ => (Nat.max (S b) i, Nat.max b (Nat.max (vlevel_eval xs x) i))
  end.
Proof.
  unfold low,high. cbn [vlevel_eval]. rewrite !strat_numeral_eval.
  destruct (vlevel_eval xs y);cbn;auto with arith.
Qed.

Local Ltac unpack_pair e :=
  pose proof (f_equal fst e) as p; pose proof (f_equal snd e) as q;
  cbn [fst snd] in p,q.

Lemma hole b y x xs : ~ leap (low b y) (high b y x) b xs.
Proof.
  pose proof (read_pair b y x xs) as e. cbv zeta in e. unfold leap.
  destruct (vlevel_eval xs y);unpack_pair e;lia.
Qed.

Lemma read_cut J rs b y x :
  (forall t, t <> b -> exists xs, leap (low b y) (high b y x) t xs) ->
  ((exists xs, gap (low b y) (high b y x) xs) \/ escapes J rs) ->
  (summary J rs (low b y) (high b y x) <-> crosses J rs b).
Proof.
  intros rest esc. split.
  - intros [p _]. destruct (p b) as [[xs bad]|yes]; [exact (False_ind _ (hole bad))|assumption].
  - intro yes. split;[|exact esc]. intro t. destruct (Nat.eq_dec t b) as [->|ne];auto.
Qed.

Lemma below b y x t : t < b -> vlevel_eval [] y = 0 ->
  exists xs, leap (low b y) (high b y x) t xs.
Proof.
  intros lt zero. exists []. pose proof (read_pair b y x []) as e. cbv zeta in e.
  rewrite zero in e. unpack_pair e. unfold leap. lia.
Qed.

Lemma wide_cut J rs b :
  summary J rs (low b (VLParam 1)) (high b (VLParam 1) a) <-> crosses J rs b.
Proof.
  apply read_cut.
  - intros t ne. destruct (Nat.lt_ge_cases t b) as [lt|ge].
    + apply below;[exact lt|reflexivity].
    + exists [S t;1]. pose proof (read_pair b (VLParam 1) a [S t;1]) as e.
      cbv zeta in e. cbn [vlevel_eval nth a] in e. unpack_pair e. unfold leap. lia.
  - left. set (z := depth (high b (VLParam 1) a)).
    exists [S (S b + z);1].
    pose proof (read_pair b (VLParam 1) a [S (S b + z);1]) as e.
    cbv zeta in e. cbn [vlevel_eval nth a] in e. unpack_pair e.
    unfold gap. fold z. lia.
Qed.

Lemma thin_cut J rs b : escapes J rs ->
  (summary J rs (low b a) (high b a (VLSucc a)) <-> crosses J rs b).
Proof.
  intro h. apply read_cut;[|now right].
  intros t ne. destruct (Nat.lt_ge_cases t b) as [lt|ge].
  - apply below;[exact lt|reflexivity].
  - exists [t]. pose proof (read_pair b a (VLSucc a) [t]) as e.
    cbv zeta in e. cbn [vlevel_eval nth a] in e. destruct t;[lia|].
    unpack_pair e. unfold leap. lia.
Qed.

Lemma legal_low W b y : vlevel_wf W y -> vlevel_wf W (low b y).
Proof. intro h. exact (conj (vlevel_wf_mono _ (Nat.le_0_l W) (strat_numeral_wf _)) h). Qed.

Lemma legal_high W b y x : vlevel_wf W y -> vlevel_wf W x -> vlevel_wf W (high b y x).
Proof.
  intros h g. exact (conj (vlevel_wf_mono _ (Nat.le_0_l W) (strat_numeral_wf _)) (conj g h)).
Qed.

Definition spare (K:width) rs ss := exists c, unused c rs /\ unused c ss /\ 0 < K c.

Theorem one_exact J K rs ss : valid J K rs -> valid J K ss ->
  (spare K rs ss \/ escapes J rs) -> (stable J K rs ss 1 <-> profile J rs ss).
Proof.
  intros r s available. split; [|intro h;exact (@stable_all _ _ _ _ 1 h)].
  intro h. pose proof (flag r s h) as esc. split; [intro b|assumption].
  destruct available as [[c [f [g pos]]]|e].
  - rewrite <- !wide_cut.
    refine (@query J K rs ss r s h c _ _ f g (legal_low _ _) (legal_high _ _ _));
      cbn [vlevel_wf a];lia.
  - destruct (fresh rs ss) as [c [f g]].
    rewrite <- (thin_cut b e),<- (thin_cut b (proj1 esc e)).
    refine (@query J K rs ss r s h c _ _ f g (legal_low _ _) (legal_high _ _ _));
      cbn [vlevel_wf a];lia.
Qed.

Print Assumptions old.
Print Assumptions row_ok.
Print Assumptions single_row.
Print Assumptions result.
Print Assumptions query.
Print Assumptions flag.
Print Assumptions read_pair.
Print Assumptions hole.
Print Assumptions read_cut.
Print Assumptions below.
Print Assumptions wide_cut.
Print Assumptions thin_cut.
Print Assumptions legal_low.
Print Assumptions legal_high.
Print Assumptions one_exact.
