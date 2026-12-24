(** Every finite block has the selector spectrum of one recursor
    with motive level the pointwise maximum. This equality of spectra
    also covers levels with free variables. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank Spectrum Unbounded Numerical StratClosed
  Universal LabelledProgram Escape ProgramEscape ProgramCollapse Eventual
  PromoteGraph LimitDecl LimitTelescope FibreLevel FibreBound FibreSpectrum
  JoinLevel MultiDecl MultiTransfer MultiGraph.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition peak rs := combined (levels rs).

Section Spectrum.
Context {rs:list entry} (ok:valid rs).
Let E := world rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma peak_wf : vlevel_wf 1 (peak rs).
Proof. exact (combined_wf (proj2 ok)). Qed.

Lemma join_step j : at_number E j -> at_number E (vlevel_eval [j] (peak rs)).
Proof.
  intro h. unfold peak. destruct (attained (levels rs) j) as [z|[v [m e]]].
  - rewrite z. exact (at_zero wf).
  - rewrite e. apply in_map_iff in m. destruct m as [[n u] [<- p]].
    exact (step ok p h).
Qed.

Lemma orbit_reached n : at_number E (orbit (peak rs) n).
Proof. induction n as [|n ih]; [exact (at_zero wf)|exact (join_step ih)]. Qed.

Lemma common_upper b k :
  (forall v, In v (levels rs) -> vlevel_eval [b] v <= b) ->
  at_number E k -> k <= b.
Proof.
  intros cap eq. destruct (Nat.lt_ge_cases b k) as [gt|le]; [|exact le].
  exfalso. refine (@separate (cut b) rs ok (cut_sem b) (cut_ext b)
    (fun v m => cut_tracks (cap v m)) 0 (strat_numeral k) _ eq).
  unfold cut. rewrite strat_numeral_eval. exact (observes_cut gt).
Qed.

Theorem least_closed k : at_number E k <-> exists n, k <= orbit (peak rs) n.
Proof.
  split.
  - intro h. apply (proj2 (orbit_exact k peak_wf)). intros b cap.
    exact (@common_upper b k (fun v m => Nat.le_trans _ _ _ (member_le b m) cap) h).
  - intros [n le]. exact (downward wf le (orbit_reached n)).
Qed.

Theorem numbers k : at_number E k <-> reaches (peak rs) k = true.
Proof. rewrite (least_closed k), (reaches_iff k peak_wf). reflexivity. Qed.

Theorem no_symbolic : ~ equal_selectors E 1 a.
Proof.
  refine (@separate Eventual.L rs ok hierarchy eventual_ext _ 1 a (high_input 0)).
  intros v m. exact (eventual_tracks (proj1 (Forall_forall _ _) (proj2 ok) v m)).
Qed.

Theorem not_total : ~ collapsed E.
Proof.
  intro all. apply no_symbolic.
  exact (proj2 (@selector_spectrum E 1 a wf (le_n 1)) all).
Qed.

Theorem exact_test W u : vlevel_wf W u ->
  (equal_selectors E W u <-> succeeds (peak rs) u = true).
Proof.
  intro wu. unfold succeeds. rewrite (@selector_spectrum E W u wf wu).
  destruct (ceiling u) as [k|]; [apply numbers|].
  split; [intro h; contradiction (not_total h)|discriminate].
Qed.

Theorem one_max W u : vlevel_wf W u ->
  (equal_selectors E W u <-> equal_selectors (env (peak rs)) W u).
Proof.
  intro wu. rewrite (exact_test wu), (FibreSpectrum.exact_test peak_wf wu). reflexivity.
Qed.

Theorem numerical_iff : numerical E <-> advances (peak rs).
Proof.
  rewrite (@numerical_exact E wf), <- (orbit_unbounded peak_wf).
  split; intros h k; [exact (proj1 (least_closed k) (h k))|exact (proj2 (least_closed k) (h k))].
Qed.

Theorem activation : numerical E <->
  (exists v, In v (levels rs) /\ starts v) /\
  (exists w, In w (levels rs) /\ JoinLevel.rises w).
Proof. rewrite numerical_iff. apply combined_advances. Qed.

Theorem finite_cut : ~ advances (peak rs) -> forall k,
  at_number E k <-> k <= orbit (peak rs) 2.
Proof.
  intros stop k. rewrite (numbers k). unfold reaches.
  destruct (advances_dec (peak rs)); [contradiction|apply Nat.leb_le].
Qed.
End Spectrum.

Print Assumptions peak_wf.
Print Assumptions join_step.
Print Assumptions orbit_reached.
Print Assumptions common_upper.
Print Assumptions least_closed.
Print Assumptions numbers.
Print Assumptions no_symbolic.
Print Assumptions not_total.
Print Assumptions exact_test.
Print Assumptions one_max.
Print Assumptions numerical_iff.
Print Assumptions activation.
Print Assumptions finite_cut.
