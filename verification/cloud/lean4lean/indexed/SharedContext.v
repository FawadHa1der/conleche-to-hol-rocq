(** The full invariant under adding common recursors. A constant output
    exposes one cut. A successor output exposes escape independently. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax SemanticModel PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded StratClosed LimitDecl MultiDecl
  FlexDecl SharedDecl SharedLevel SharedSearch SharedSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition agrees J K rs ss := forall W u, vlevel_wf W u ->
  (equal_selectors (world J K rs) W u <-> equal_selectors (world J K ss) W u).
Definition keeps (J L:ranks) (rs:list entry) :=
  forall n v, In (n,v) rs -> L n = J n.
Definition contextual J K rs ss := forall L ts,
  keeps J L rs -> keeps J L ss ->
  valid L K (ts ++ rs) -> valid L K (ts ++ ss) -> agrees L K (ts ++ rs) (ts ++ ss).
Definition profile J rs ss :=
  (forall b, crosses J rs b <-> crosses J ss b) /\ (escapes J rs <-> escapes J ss).

Lemma added J L rs ts p : keeps J L rs ->
  (witness L (ts ++ rs) p <-> witness L ts p \/ witness J rs p).
Proof.
  intro k. split.
  - intros [n [v [xs [m h]]]]. apply in_app_iff in m. destruct m as [m|m].
    + left. now exists n,v,xs.
    + rewrite (k n v m) in h. right. now exists n,v,xs.
  - intros [[n [v [xs [m h]]]]|[n [v [xs [m h]]]]]; exists n,v,xs;
      rewrite in_app_iff; [auto|rewrite (k n v m); auto].
Qed.

Lemma total J K rs : valid J K rs ->
  (collapsed (world J K rs) <-> (forall b, crosses J rs b) /\ escapes J rs).
Proof.
  intro ok. rewrite (collapse_exact ok). unfold totalb.
  now rewrite andb_true_iff,(all_spec ok),(escape_spec ok).
Qed.

Lemma agreement J K rs ss : valid J K rs -> valid J K ss ->
  profile J rs ss -> agrees J K rs ss.
Proof.
  intros r s [c g] W u w.
  rewrite (selector_spectrum (VEnvDeclsWF_to_VEnvWF (trace r)) w),
    (selector_spectrum (VEnvDeclsWF_to_VEnvWF (trace s)) w).
  destruct (ceiling u) as [k|].
  - rewrite (rank_exact r),(rank_exact s). split; intros h b hi; apply c,h,hi.
  - rewrite (total r),(total s),g. split; intros [h e]; split; auto; intro b; apply c,h.
Qed.

Theorem extend J K rs ss : profile J rs ss -> contextual J K rs ss.
Proof.
  intros [c g] L ts kr ks r s. apply (agreement r s). split.
  - intro b. unfold crosses in *. now rewrite (added ts _ kr),(added ts _ ks),c.
  - unfold escapes in *. now rewrite (added ts _ kr),(added ts _ ks),g.
Qed.

Definition unused n (rs:list entry) :=
  ~ In n (nameB::nameL::nameR::map fst rs).

Lemma fresh rs ss : exists n, unused n rs /\ unused n ss.
Proof.
  set (ns := nameB::nameL::nameR::map (@fst name VLevel) rs ++ map fst ss).
  set (code := fun n => match n with NameNum _ i => N.to_nat i | _ => 0 end).
  set (k := list_max (map code ns)).
  set (n := NameNum NameAnon (N.of_nat (S k))).
  assert (h : ~ In n ns).
  { intro m. pose proof (proj1 (list_max_le (map code ns) k) (le_n k)) as bound.
    rewrite Forall_forall in bound. specialize (bound _ (in_map code _ _ m)).
    change (N.to_nat (N.of_nat (S k)) <= k) in bound. rewrite Nat2N.id in bound. lia. }
  exists n. unfold ns in h. unfold unused. cbn [In] in *. rewrite in_app_iff in h. tauto.
Qed.

Definition assign (J:ranks) c : ranks := fun n => if name_eqb n c then a else J n.

Lemma keep_old J c rs : unused c rs -> keeps J (assign J c) rs.
Proof.
  intros no n v m. unfold assign. destruct (name_eqb n c) eqn:e; [|reflexivity].
  apply name_eqb_eq in e. subst n. exfalso. apply no. right; right; right.
  exact (in_map fst _ _ m).
Qed.

Lemma probe_ok J K rs c v : valid J K rs -> unused c rs -> vlevel_wf 1 v ->
  valid (assign J c) K ([(c,v)] ++ rs).
Proof.
  intros [nd w] no ok. split.
  - cbn [app map fst]. rewrite !NoDup_cons_iff in nd. rewrite !NoDup_cons_iff. unfold unused in no. cbn [In] in *. intuition congruence.
  - intros n u [e|m].
    + injection e as <- <-. unfold assign. rewrite name_eqb_refl. split.
      * exact (Nat.lt_0_succ _).
      * exact (vlevel_wf_mono _ (le_n_S _ _ (Nat.le_0_l _)) ok).
    + rewrite (keep_old J no m). exact (w n u m).
Qed.

Section Detect.
Context {J:ranks} {K:width} {rs:list entry} {c:name}
  (ok:valid J K rs) (free:unused c rs).
Let L := assign J c.

Lemma seed b :
  at_number (world L K ([(c,strat_numeral b)] ++ rs)) (S b) <-> crosses J rs b.
Proof.
  pose proof (probe_ok ok free (vlevel_wf_mono _ (Nat.le_0_l 1) (strat_numeral_wf b))) as good.
  unfold L. rewrite (rank_exact good). split.
  - intro h. specialize (h b (le_n _)). unfold crosses in h.
    apply (added _ _ (keep_old J free)) in h.
    destruct h as [[n [v [xs [[e|[]] [_ bad]]]]]|p]; [|exact p].
    injection e as <- <-. rewrite strat_numeral_eval in bad. lia.
  - intros h i t. unfold crosses. apply (added _ _ (keep_old J free)).
    destruct (Nat.eq_dec i b) as [->|ne]; [now right|].
    left. exists c,(strat_numeral b),[]. split; [now left|].
    unfold leap,assign. rewrite name_eqb_refl,strat_numeral_eval. cbn. lia.
Qed.

Lemma open_probe :
  equal_selectors (world L K ([(c,VLSucc a)] ++ rs)) 1 a <-> escapes J rs.
Proof.
  pose proof (@probe_ok J K rs c (VLSucc a) ok free (le_n 1)) as good.
  unfold L. rewrite (@selector_spectrum _ 1 a (VEnvDeclsWF_to_VEnvWF (trace good)) (le_n 1)).
  cbn [a ceiling]. rewrite (total good). unfold escapes.
  rewrite (added _ _ (keep_old J free)). split.
  - intros [_ [[n [v [xs [[e|[]] h]]]]|h]]; [|exact h].
    injection e as <- <-. unfold gap,assign in h. rewrite name_eqb_refl in h. cbn in h. lia.
  - intro h. split; [|now right]. intro b. exists c,(VLSucc a),[b].
    split; [now left|]. unfold leap,assign. rewrite name_eqb_refl. cbn. lia.
Qed.
End Detect.

Theorem context_exact J K rs ss : valid J K rs -> valid J K ss ->
  (contextual J K rs ss <-> profile J rs ss).
Proof.
  intros r s. split; [|apply extend]. intro h.
  destruct (fresh rs ss) as [c [f g]].
  assert (probe : forall v, vlevel_wf 1 v ->
    agrees (assign J c) K ([(c,v)] ++ rs) ([(c,v)] ++ ss)).
  { intros v w. exact (h _ _ (keep_old J f) (keep_old J g)
      (probe_ok r f w) (probe_ok s g w)). }
  split.
  - intro b. rewrite <- (seed r f b),<- (seed s g b).
    exact (probe _ (vlevel_wf_mono _ (Nat.le_0_l 1) (strat_numeral_wf b)) _ _ (strat_numeral_wf (S b))).
  - rewrite <- (open_probe r f),<- (open_probe s g).
    exact (probe (VLSucc a) (le_n 1) 1 a (le_n 1)).
Qed.

Print Assumptions added.
Print Assumptions total.
Print Assumptions agreement.
Print Assumptions extend.
Print Assumptions fresh.
Print Assumptions keep_old.
Print Assumptions probe_ok.
Print Assumptions seed.
Print Assumptions open_probe.
Print Assumptions context_exact.
