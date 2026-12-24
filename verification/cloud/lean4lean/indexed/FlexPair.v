(** Retain original entries, including their original universe arities.
    If one uses an extra universe, retain it along with a starter.
    Otherwise lift the unary pair through the sampling map. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import LimitDecl JoinLevel MultiDecl MultiPair MultiContext
  FlexDecl FlexLevel FlexBounds FlexSpectrum FlexContext.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma restrict K rs ss : valid K rs -> incl ss rs -> NoDup (map fst ss) -> valid K ss.
Proof.
  intros [nd w] sub good. split.
  - pose proof (incl_map fst sub) as less. rewrite !NoDup_cons_iff in nd |- *.
    cbn [In] in nd |- *. unfold incl in less. firstorder.
  - intros n v m. exact (w _ _ (sub _ m)).
Qed.

Lemma preimage K rs ys : incl ys (shadow K rs) ->
  exists ss, incl ss rs /\ shadow K ss = ys.
Proof.
  induction ys as [|y ys ih].
  - intros _. exists []. split; [intros x []|reflexivity].
  - intro sub. destruct (ih (fun x h => sub x (or_intror h))) as (ss & inc & <-).
    pose proof (sub y (or_introl eq_refl)) as at_y.
    unfold shadow in at_y. apply in_map_iff in at_y. destruct at_y as [r [<- here]].
    exists (r::ss). split; [|reflexivity]. intros x [<-|p]; [exact here|exact (inc x p)].
Qed.

Lemma start_witness K rs : starts (peak K rs) <->
  exists n v, In (n,v) rs /\ starts (sample (K n) v).
Proof.
  unfold peak. rewrite combined_starts. split.
  - intros [v [m p]]. apply in_map_iff in m. destruct m as [[n u] [<- mem]]. now exists n,u.
  - intros [n [v [m p]]]. exists (sample (K n) v). split; [|exact p].
    apply in_map_iff. exists (n,v). now split.
Qed.

Lemma grows K rs ss : incl ss rs ->
  (starts (peak K ss) -> starts (peak K rs)) /\ (release K ss -> release K rs).
Proof.
  intro sub. rewrite !start_witness. split; intros [n [v [m h]]];
    exists n,v; exact (conj (sub _ m) h).
Qed.

Lemma keep K rs n v m u : valid K rs -> In (n,v) rs -> In (m,u) rs ->
  exists ss, incl ss rs /\ valid K ss /\ length ss <= 2 /\ In (n,v) ss /\ In (m,u) ss.
Proof.
  intros ok a b. destruct (name_eqb n m) eqn:e.
  - apply name_eqb_eq in e. subst m.
    assert (nd : NoDup (map fst rs)) by (destruct ok as [d _]; rewrite !NoDup_cons_iff in d; tauto).
    pose proof (@member_unique name rs nd n v u a b) as same. subst u.
    assert (sub : incl [(n,v)] rs) by (intros x [<-|[]];exact a).
    exists [(n,v)]. split; [exact sub|]. split.
    + apply (restrict ok sub). constructor; [tauto|constructor].
    + cbn. intuition.
  - assert (sub : incl [(n,v);(m,u)] rs) by (intros x [<-|[<-|[]]];assumption).
    exists [(n,v);(m,u)]. split; [exact sub|]. split.
    + apply (restrict ok sub). constructor; [|constructor;[tauto|constructor]].
      cbn. intros [same|[]]. subst m. rewrite name_eqb_refl in e. discriminate.
    + cbn. intuition.
Qed.

Theorem two_suffice K rs : valid K rs ->
  exists ss, incl ss rs /\ valid K ss /\ length ss <= 2 /\ contextual K ss rs.
Proof.
  intro ok. destruct (release_dec K rs) as [yes|no].
  - destruct yes as [n [v [mem h]]].
    assert (exists m u, In (m,u) rs /\ (starts (peak K rs) -> starts (sample (K m) u))).
    { destruct (lt_dec 0 (vlevel_eval [0] (peak K rs))) as [pos|idle].
      - destruct (proj1 (start_witness K rs) pos) as [m [u [p q]]]. exists m,u. auto.
      - exists n,v. split; [exact mem|]. intro bad. contradiction. }
    destruct H as (m & u & p & q).
    destruct (keep ok mem p) as (ss & sub & good & len & a & b).
    exists ss. split; [exact sub|]. split; [exact good|]. split; [exact len|].
    apply extend. split.
    + split; [exact (proj1 (grows K sub))|].
      intro pos. apply start_witness. exists m,u. auto.
    + assert (rel : release K ss) by (now exists n,v).
      split; [split; [exact (proj2 (grows K sub))|tauto]|tauto].
  - destruct (robust_pair (shadow_valid ok)) as (ys & inc & len & good & eq).
    destruct (preimage inc) as (ss & sub & <-).
    pose proof (named_distinct good) as nd. rewrite names in nd.
    pose proof (restrict ok sub nd) as g.
    exists ss. split; [exact sub|]. split; [exact g|]. split.
    + unfold shadow in len. now rewrite length_map in len.
    + apply extend. split.
      * rewrite <- (old_start g), <- (old_start ok).
        exact (eq [] good (shadow_valid ok) 0 _ (StratClosed.strat_numeral_wf 1)).
      * pose proof (proj2 (grows K sub)). tauto.
Qed.

Print Assumptions restrict.
Print Assumptions preimage.
Print Assumptions start_witness.
Print Assumptions grows.
Print Assumptions keep.
Print Assumptions two_suffice.
