(** A single common seed still suffices with independent universes.
    Starting and free growth are separate tests. The old positive
    barriers matter only if neither side permits free growth. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded StratClosed LimitDecl FibreLevel
  JoinLevel MultiDecl MultiSpectrum PairInvariant MultiContext
  FlexDecl FlexLevel FlexBounds FlexSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition shadow (K:width) (rs:list entry) : list entry :=
  map (fun r => (fst r, sample (K (fst r)) (snd r))) rs.

Lemma names K rs : map fst (shadow K rs) = map fst rs.
Proof. unfold shadow. now rewrite map_map. Qed.

Lemma shadow_valid K rs : valid K rs -> MultiDecl.valid (shadow K rs).
Proof.
  intros [nd _]. split; [now rewrite names|].
  unfold levels,shadow. rewrite map_map. apply Forall_forall.
  intros v h. apply in_map_iff in h. destruct h as [r [<- _]]. apply sample_wf.
Qed.

Lemma shadow_peak K rs : MultiSpectrum.peak (shadow K rs) = peak K rs.
Proof. unfold MultiSpectrum.peak,levels,shadow. now rewrite map_map. Qed.

Lemma same K rs W u : valid K rs -> ~ total K rs -> vlevel_wf W u ->
  (equal_selectors (world K rs) W u <-> equal_selectors (MultiDecl.world (shadow K rs)) W u).
Proof.
  intros ok no w. rewrite (exact_test ok w), (MultiSpectrum.exact_test (shadow_valid ok) w),
    shadow_peak. unfold passes. destruct (total_dec K rs); [contradiction|reflexivity].
Qed.

Lemma start_app K ts rs :
  starts (peak K (ts ++ rs)) <-> starts (peak K ts) \/ starts (peak K rs).
Proof.
  unfold peak,samples. rewrite map_app, !combined_starts.
  split.
  - intros [v [m p]]. apply in_app_iff in m. destruct m; [left|right]; now exists v.
  - intros [[v [m p]]|[v [m p]]]; exists v; rewrite in_app_iff; tauto.
Qed.

Lemma release_app K ts rs :
  release K (ts ++ rs) <-> release K ts \/ release K rs.
Proof.
  split.
  - intros [n [v [m h]]]. apply in_app_iff in m. destruct m; [left|right]; now exists n,v.
  - intros [[n [v [m h]]]|[n [v [m h]]]]; exists n,v; rewrite in_app_iff; tauto.
Qed.

Definition agree K rs ss := forall W u, vlevel_wf W u ->
  (equal_selectors (world K rs) W u <-> equal_selectors (world K ss) W u).
Definition contextual K rs ss := forall ts,
  valid K (ts ++ rs) -> valid K (ts ++ ss) -> agree K (ts ++ rs) (ts ++ ss).

Definition matches K rs ss :=
  (starts (peak K rs) <-> starts (peak K ss)) /\
  (release K rs <-> release K ss) /\
  (~ release K rs -> MultiContext.contextual (shadow K rs) (shadow K ss)).

Lemma dormant K rs W u : valid K rs -> ~ starts (peak K rs) ->
  vlevel_wf W u -> (equal_selectors (world K rs) W u <-> vlevel_equiv u VLZero).
Proof.
  intros ok idle w.
  rewrite (selector_spectrum (VEnvDeclsWF_to_VEnvWF (trace ok)) w), <- (ceiling_some u 0).
  destruct (ceiling u) as [[|k]|].
  - split; [reflexivity|intros; exact (at_zero (VEnvDeclsWF_to_VEnvWF (trace ok)))].
  - split; [intro h;pose proof (idle_stop ok idle h); lia|discriminate].
  - split; [exact (fun h => False_rect _ (no_total ok (fun t => idle (proj1 t)) h))|discriminate].
Qed.

Theorem extend K rs ss : matches K rs ss -> contextual K rs ss.
Proof.
  intros [p [q h]] ts r s W u w.
  assert (a : starts (peak K (ts ++ rs)) <-> starts (peak K (ts ++ ss)))
    by now rewrite !start_app,p.
  assert (b : release K (ts ++ rs) <-> release K (ts ++ ss))
    by now rewrite !release_app,q.
  destruct (lt_dec 0 (vlevel_eval [0] (peak K (ts ++ rs)))) as [pos|idle].
  - destruct (release_dec K (ts ++ rs)) as [yes|no].
    + rewrite (exact_test r w), (exact_test s w).
      unfold passes. destruct (total_dec K (ts ++ rs)), (total_dec K (ts ++ ss));
        unfold total in *; fold (starts (peak K (ts ++ rs))) in pos; tauto.
    + rewrite (same r (fun t => no (proj2 t)) w),
        (same s (fun t => no (proj2 b (proj2 t))) w).
      rewrite release_app in no.
      pose proof (shadow_valid r) as x. pose proof (shadow_valid s) as y.
      unfold shadow in *. rewrite map_app in x,y. rewrite map_app, map_app.
      exact (h (fun bad => no (or_intror bad)) _ x y W u w).
  - rewrite (dormant r idle w), (dormant s (fun t => idle (proj2 a t)) w). reflexivity.
Qed.

Lemma seeded K n rs : valid K rs -> fresh n rs -> valid K (seed n rs).
Proof.
  intros [nd w] free. split.
  - unfold seed. cbn [map fst]. rewrite !NoDup_cons_iff in nd |- *.
    unfold fresh in free. cbn [In] in *. intuition try congruence. now constructor.
  - intros m v [e|p]; [injection e as <- <-; exact I|exact (w _ _ p)].
Qed.

Lemma seed_total K n rs : total K (seed n rs) <-> release K rs.
Proof.
  assert (pos : starts (peak K (seed n rs))).
  { apply combined_starts. exists one. split; [now left|exact (le_n 1)]. }
  split.
  - intros [_ [m [v [[e|p] h]]]].
    + injection e as <- <-. discriminate.
    + now exists m,v.
  - intros [m [v [p h]]]. split; [exact pos|]. exists m,v. split; [now right|exact h].
Qed.

Lemma symbolic K rs : valid K rs -> (equal_selectors (world K rs) 1 a <-> total K rs).
Proof.
  intro ok. exact (iff_trans (@selector_spectrum _ 1 a
    (VEnvDeclsWF_to_VEnvWF (trace ok)) (le_n 1)) (collapse_exact ok)).
Qed.

Lemma old_start K rs : valid K rs ->
  (at_number (MultiDecl.world (shadow K rs)) 1 <-> starts (peak K rs)).
Proof.
  intro ok. rewrite <- shadow_peak.
  pose proof (MultiContext.first_probe (shadow_valid ok)) as h.
  unfold invariant in h. unfold starts.
  split.
  - intro t. destruct (le_dec (vlevel_eval [0] (MultiSpectrum.peak (shadow K rs))) 0)
      as [bound|pos]; [contradiction (proj1 h bound t)|lia].
  - intro pos. destruct (MultiSpectrum.numbers (shadow_valid ok) 1) as [x y].
    destruct (reaches (MultiSpectrum.peak (shadow K rs)) 1) eqn:e; [now apply y|].
    assert (bad : ~ at_number (MultiDecl.world (shadow K rs)) 1) by (intro p;discriminate (x p)).
    pose proof (proj2 h bad). lia.
Qed.

Theorem characterize K rs ss : valid K rs -> valid K ss ->
  (contextual K rs ss <-> matches K rs ss).
Proof.
  intros r s. split; [|apply extend].
  intro h. destruct (fresh_both rs ss) as [n [a b]].
  pose proof (seeded r a) as x. pose proof (seeded s b) as y.
  pose proof (h [(n,one)] x y) as ext.
  change (agree K (seed n rs) (seed n ss)) in ext.
  assert (p : starts (peak K rs) <-> starts (peak K ss)).
  { rewrite <- (start_exact r), <- (start_exact s). exact (h [] r s 0 _ (strat_numeral_wf 1)). }
  assert (q : release K rs <-> release K ss).
  { rewrite <- (seed_total K n rs), <- (seed_total K n ss), <- (symbolic x), <- (symbolic y).
    exact (ext 1 LimitDecl.a (le_n 1)). }
  split; [exact p|]. split; [exact q|].
  intro no. apply (proj2 (@MultiContext.basis _ _ n (shadow_valid r) (shadow_valid s)
    ltac:(unfold fresh; now rewrite names) ltac:(unfold fresh; now rewrite names))).
  split; [now rewrite (old_start r), (old_start s)|].
  intros W u w. specialize (ext W u w).
  rewrite (same x (fun t => no (proj1 (seed_total _ _ _) t)) w),
    (same y (fun t => no (proj2 q (proj1 (seed_total _ _ _) t))) w) in ext.
  exact ext.
Qed.

Definition profile K rs :=
  (Nat.ltb 0 (vlevel_eval [0] (peak K rs)),
   if release_dec K rs then None else Some (PairInvariant.profile (shadow K rs))).

Theorem contextual_exact K rs ss : valid K rs -> valid K ss ->
  (contextual K rs ss <-> profile K rs = profile K ss).
Proof.
  intros r s. rewrite (characterize r s). unfold matches,profile.
  rewrite (MultiContext.contextual_exact (shadow_valid r) (shadow_valid s)).
  assert (p : (starts (peak K rs) <-> starts (peak K ss)) <->
    (0 <? vlevel_eval [0] (peak K rs)) = (0 <? vlevel_eval [0] (peak K ss))).
  { unfold starts. rewrite <- !Nat.ltb_lt. destruct (0 <? _), (0 <? _); intuition discriminate. }
  rewrite p.
  destruct (release_dec K rs), (release_dec K ss);
    split; [intros [e _]; now rewrite e |intros e; injection e; tauto
           |tauto|discriminate|tauto|discriminate
           |intros [e [_ h]];now rewrite e,h|intros e;injection e;intuition congruence].
Qed.

Theorem contextual_dec K rs ss : valid K rs -> valid K ss ->
  {contextual K rs ss} + {~ contextual K rs ss}.
Proof.
  intros r s. destruct (Bool.bool_dec (0 <? vlevel_eval [0] (peak K rs))
    (0 <? vlevel_eval [0] (peak K ss))) as [e|e].
  - destruct (release_dec K rs) as [a|a], (release_dec K ss) as [b|b].
    + left. apply extend. unfold matches,starts. rewrite <- !Nat.ltb_lt, e. tauto.
    + right. rewrite characterize by assumption. unfold matches. tauto.
    + right. rewrite characterize by assumption. unfold matches. tauto.
    + destruct (MultiContext.contextual_dec (shadow_valid r) (shadow_valid s)).
      * left. apply extend. unfold matches,starts. rewrite <- !Nat.ltb_lt, e. tauto.
      * right. rewrite characterize by assumption. unfold matches. tauto.
  - right. rewrite (contextual_exact r s). unfold profile. congruence.
Defined.

Print Assumptions names.
Print Assumptions shadow_valid.
Print Assumptions shadow_peak.
Print Assumptions same.
Print Assumptions start_app.
Print Assumptions release_app.
Print Assumptions dormant.
Print Assumptions extend.
Print Assumptions seeded.
Print Assumptions seed_total.
Print Assumptions symbolic.
Print Assumptions old_start.
Print Assumptions characterize.
Print Assumptions contextual_exact.
Print Assumptions contextual_dec.
