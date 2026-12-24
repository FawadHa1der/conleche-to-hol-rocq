(** Exact spectrum with a shared family universe and any number of
    independent recursor universes. A rank-one starting witness and
    a free-growth witness may belong to different recursors. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  FibreLevel JoinLevel MultiDecl FlexDecl FlexTransfer FlexLevel FlexBounds.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma release_dec K rs : {release K rs} + {~ release K rs}.
Proof.
  induction rs as [|[n v] rs ih]; [right; intros [? [? [[] _]]]|].
  destruct (ceiling (probe (K n) v)) eqn:e.
  - destruct ih as [yes|no].
    + left. destruct yes as [m [u [p q]]]. exists m,u. split; [now right|exact q].
    + right. intros [m [u [[h|p] q]]].
      * injection h as <- <-. unfold free in q. congruence.
      * apply no. now exists m,u.
  - left. exists n,v. split; [now left|exact e].
Defined.

Lemma total_dec K rs : {total K rs} + {~ total K rs}.
Proof.
  destruct (lt_dec 0 (vlevel_eval [0] (peak K rs))) as [s|z].
  - destruct (release_dec K rs); [left; split; assumption|right; intros [_ bad]; contradiction].
  - right. intros [p _]. contradiction.
Defined.

Definition passes K rs u :=
  if total_dec K rs then true
  else match ceiling u with Some j => reaches (peak K rs) j | None => false end.

Section Classification.
Context {K:width} {rs:list entry} (ok:valid K rs).
Let E := world K rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma numeric_step j n v : In (n,v) rs -> at_number E j ->
  at_number E (vlevel_eval [j] (sample (K n) v)).
Proof.
  intros mem hit. rewrite sample_eval.
  set (xs := repeat 1 (K n)).
  pose proof (strat_subst_wf xs) as sub.
  pose proof (strat_numeral_wf j) as w.
  pose proof (activate ok mem w sub hit) as h.
  apply (selector_spectrum wf (vlevel_inst_wf_any v (Forall_cons _ w sub))) in h.
  pose proof (proj2 (ceiling_some _ _) (strat_subst_eval (j::xs) v)) as c.
  cbn [map] in c. rewrite c in h. exact h.
Qed.

Lemma join_step j : at_number E j -> at_number E (vlevel_eval [j] (peak K rs)).
Proof.
  intro h. unfold peak. destruct (attained (samples K rs) j) as [z|[v [m e]]].
  - rewrite z. exact (at_zero wf).
  - rewrite e. apply in_map_iff in m. destruct m as [[n u] [<- p]].
    exact (numeric_step p h).
Qed.

Lemma orbit_reached n : at_number E (orbit (peak K rs) n).
Proof. induction n as [|n ih]; [exact (at_zero wf)|exact (join_step ih)]. Qed.

Theorem start_exact : at_number E 1 <-> starts (peak K rs).
Proof.
  split.
  - intro h. destruct (lt_dec 0 (vlevel_eval [0] (peak K rs))) as [p|z]; [exact p|].
    exact (False_rect _ (Nat.nle_succ_diag_l 0 (idle_stop ok z h))).
  - intro pos. exact (downward wf pos (join_step (at_zero wf))).
Qed.

Theorem activation : total K rs -> collapsed E.
Proof.
  intros [pos [n [v [m f]]]].
  assert (hit : equal_selectors E 1 one).
  { exact (proj2 (@selector_spectrum E 1 one wf I) (proj2 start_exact pos)). }
  pose proof (proj1 (@selector_spectrum E 1 (probe (K n) v) wf (probe_wf _ _))
    (activate ok m (I : vlevel_wf 1 one)
      (@many_wf 1 a (K n) (le_n 1)) hit)) as h.
  unfold free in f. rewrite f in h. exact h.
Qed.

Theorem collapse_exact : collapsed E <-> total K rs.
Proof.
  split; [|exact activation]. intro h. destruct (total_dec K rs) as [y|no].
  - exact y.
  - exact (False_rect _ (no_total ok no h)).
Qed.

Lemma all_numbers : total K rs -> forall j, at_number E j.
Proof.
  intro h. apply (proj1 (numerical_exact wf)).
  intros G x y T g. exact (activation h x y T g).
Qed.

Theorem ordinary j : ~ total K rs ->
  (at_number E j <-> reaches (peak K rs) j = true).
Proof.
  intro no. rewrite (reaches_iff j (well K rs)). split.
  - intro hit. exact (proj2 (orbit_exact j (well K rs)) (upper ok no hit)).
  - intros [n le]. exact (downward wf le (orbit_reached n)).
Qed.

Theorem exact_test W u : vlevel_wf W u ->
  (equal_selectors E W u <-> passes K rs u = true).
Proof.
  intro w. unfold E,passes. rewrite (selector_spectrum wf w).
  destruct (total_dec K rs) as [yes|no], (ceiling u) as [j|].
  - split; [reflexivity|intro; exact (all_numbers yes j)].
  - split; [reflexivity|intro; exact (activation yes)].
  - exact (ordinary j no).
  - split; [intro h; contradiction (no_total ok no h)|discriminate].
Qed.

Theorem numerical_iff : numerical E <-> total K rs \/ advances (peak K rs).
Proof.
  unfold E. rewrite (numerical_exact wf). destruct (total_dec K rs) as [yes|no].
  - split; [intros; now left|intro; exact (all_numbers yes)].
  - rewrite <- (orbit_unbounded (well K rs)). split.
    + intro all. right. intro j. apply (proj1 (reaches_iff j (well K rs))).
      exact (proj1 (ordinary j no) (all j)).
    + intros [bad|orb]; [contradiction|].
      intro j. apply (proj2 (ordinary j no)). now apply (proj2 (reaches_iff j (well K rs))).
Qed.

Theorem finite_cut : ~ numerical E -> forall j,
  at_number E j <-> j <= orbit (peak K rs) 2.
Proof.
  intros no j. rewrite numerical_iff in no.
  rewrite (ordinary j ltac:(tauto)). unfold reaches.
  destruct (advances_dec (peak K rs)); [tauto|apply Nat.leb_le].
Qed.
End Classification.

Print Assumptions release_dec.
Print Assumptions total_dec.
Print Assumptions numeric_step.
Print Assumptions join_step.
Print Assumptions orbit_reached.
Print Assumptions start_exact.
Print Assumptions activation.
Print Assumptions collapse_exact.
Print Assumptions all_numbers.
Print Assumptions ordinary.
Print Assumptions exact_test.
Print Assumptions numerical_iff.
Print Assumptions finite_cut.
