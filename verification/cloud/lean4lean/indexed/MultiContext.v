(** Equivalence of selector spectra under extensions of the recursor
    list within the same inductive block. The unextended test and a
    single extra recursor at constant level one form a complete basis. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import Syntax SemanticModel PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum StratClosed LimitDecl FibreLevel JoinLevel
  MultiDecl MultiSpectrum MultiPair PairInvariant.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition agree rs ss := forall W u, vlevel_wf W u ->
  (equal_selectors (world rs) W u <-> equal_selectors (world ss) W u).

Definition contextual rs ss := forall ts,
  valid (ts ++ rs) -> valid (ts ++ ss) -> agree (ts ++ rs) (ts ++ ss).

Definition seed (n:name) rs := (n,one)::rs.

Definition fresh (n:name) (rs:list entry) :=
  ~ In n (nameB::nameL::nameR::map fst rs).

Lemma valid_seed n rs : valid rs -> fresh n rs -> valid (seed n rs).
Proof.
  intros [d h] free. split; [|exact (Forall_cons one (I : vlevel_wf 1 one) h)].
  unfold seed. cbn [map fst]. rewrite !NoDup_cons_iff in d |- *.
  unfold fresh in free. cbn [In] in *. intuition try congruence. now constructor.
Qed.

Definition code n := match n with NameNum _ j => N.to_nat j | _ => 0 end.

Lemma fresh_both (rs ss:list entry) : exists n, fresh n rs /\ fresh n ss.
Proof.
  set (xs := nameB::nameL::nameR::map fst (rs ++ ss)).
  set (k := fold_right Nat.max 0 (map code xs)).
  assert (le : forall n, In n xs -> code n <= k).
  { unfold k. generalize xs. intros ys n. induction ys as [|y ys ih]; [contradiction|].
    cbn [map fold_right]. intros [<-|m]; [apply Nat.le_max_l|].
    exact (Nat.le_trans _ _ _ (ih m) (Nat.le_max_r _ _)). }
  set (n := NameNum NameAnon (N.of_nat (S k))).
  assert (no : ~ In n xs).
  { intro h. specialize (le _ h). unfold n in le. cbn [code] in le.
    rewrite Nat2N.id in le. lia. }
  exists n. unfold fresh. unfold xs in no. rewrite map_app in no.
  cbn [In] in no |- *. rewrite in_app_iff in no. tauto.
Qed.

Lemma agree_numbers rs ss : valid rs -> valid ss ->
  (agree rs ss <-> forall k, at_number (world rs) k <-> at_number (world ss) k).
Proof.
  intros r s. split; [intros h k; exact (h 0 _ (strat_numeral_wf k))|].
  intros nums W u w. rewrite (selector_spectrum (VEnvDeclsWF_to_VEnvWF (trace r)) w),
    (selector_spectrum (VEnvDeclsWF_to_VEnvWF (trace s)) w).
  destruct (ceiling u); [apply nums|]. pose proof (not_total r). pose proof (not_total s). tauto.
Qed.

Lemma by_invariants rs k : valid rs ->
  (at_number (world rs) k <-> forall b, invariant rs b -> k <= b).
Proof.
  intro ok. rewrite (least_closed ok k), (orbit_exact k (peak_wf ok)). reflexivity.
Qed.

Lemma invariant_app rs ss b :
  invariant (rs ++ ss) b <-> invariant rs b /\ invariant ss b.
Proof.
  unfold invariant, peak, levels. induction rs as [|[n v] rs ih];
    cbn [List.app combined map snd vlevel_eval]; [lia|].
  rewrite !Nat.max_lub_iff. rewrite ih. tauto.
Qed.

Theorem extend rs ss : (forall b, invariant rs b <-> invariant ss b) ->
  contextual rs ss.
Proof.
  intros h ts r s. apply (proj2 (agree_numbers r s)). intro k.
  rewrite (by_invariants k r), (by_invariants k s).
  split; intros test b inv; apply test; rewrite invariant_app in *; now rewrite h in *.
Qed.

Lemma first_probe rs : valid rs ->
  (invariant rs 0 <-> ~ at_number (world rs) 1).
Proof.
  intro ok. rewrite (by_invariants 1 ok). split.
  - intro h. exact (fun test => Nat.nle_succ_diag_l _ (test 0 h)).
  - intro h. destruct (le_dec (vlevel_eval [0] (peak rs)) 0) as [yes|no]; [exact yes|].
    exfalso. apply h. intros [|b] inv; [contradiction|lia].
Qed.

Lemma seed_probe rs n k : valid rs -> valid (seed n rs) ->
  (invariant rs (S k) <-> ~ at_number (world (seed n rs)) (S (S k))).
Proof.
  intros r s. rewrite (by_invariants _ s).
  assert (seeded : forall b, invariant (seed n rs) b <-> 1 <= b /\ invariant rs b).
  { intro b. unfold invariant, peak, seed, levels. cbn [map snd combined vlevel_eval one].
    apply Nat.max_lub_iff. }
  split.
  - intros cap test. specialize (test (S k) (proj2 (seeded _) (conj (le_n_S _ _ (Nat.le_0_l _)) cap))).
    lia.
  - intro h. destruct (le_dec (vlevel_eval [S k] (peak rs)) (S k)) as [yes|no]; [exact yes|].
    exfalso. apply h. intros b cap. destruct (proj1 (seeded _) cap) as [pos inv].
    rewrite (positive_invariant r pos) in inv.
    destruct (le_dec b (S k)) as [le|gt]; [|lia].
    exfalso. apply no. apply (proj2 (positive_invariant r (Nat.lt_0_succ k))). split; [tauto|lia].
Qed.

Theorem basis rs ss n : valid rs -> valid ss -> fresh n rs -> fresh n ss ->
  (contextual rs ss <->
    (at_number (world rs) 1 <-> at_number (world ss) 1) /\
    agree (seed n rs) (seed n ss)).
Proof.
  intros r s a b. pose proof (valid_seed r a) as x. pose proof (valid_seed s b) as y.
  split.
  - intro h. split.
    + exact (h [] r s 0 _ (strat_numeral_wf 1)).
    + exact (h [(n,one)] x y).
  - intros [base seeded]. apply extend. intros [|k].
    + rewrite (first_probe r), (first_probe s), base. reflexivity.
    + rewrite (seed_probe k r x), (seed_probe k s y),
        (proj1 (agree_numbers x y) seeded (S (S k))). reflexivity.
Qed.

Theorem contextual_exact rs ss : valid rs -> valid ss ->
  (contextual rs ss <-> profile rs = profile ss).
Proof.
  intros r s. rewrite (profile_exact r s). split; [|apply extend].
  intro h. destruct (fresh_both rs ss) as [n [a b]].
  destruct (proj1 (basis r s a b) h) as [zero positive].
  pose proof (valid_seed r a) as x. pose proof (valid_seed s b) as y.
  intros [|k].
  - rewrite (first_probe r), (first_probe s), zero. reflexivity.
  - rewrite (seed_probe k r x), (seed_probe k s y),
      (proj1 (agree_numbers x y) positive (S (S k))). reflexivity.
Qed.

Theorem contextual_dec rs ss : valid rs -> valid ss ->
  {contextual rs ss} + {~ contextual rs ss}.
Proof.
  intros r s. destruct (invariants_dec r s) as [yes|no].
  - left. exact (extend yes).
  - right. intro h. exact (no (proj1 (profile_exact r s) (proj1 (contextual_exact r s) h))).
Defined.

Theorem robust_pair rs : valid rs -> exists ss,
  incl ss rs /\ length ss <= 2 /\ valid ss /\ contextual ss rs.
Proof.
  intro ok. destruct (invariant_pair ok) as (ss & sub & size & good & caps).
  exists ss. exact (conj sub (conj size (conj good (extend caps)))).
Qed.

Print Assumptions valid_seed.
Print Assumptions fresh_both.
Print Assumptions agree_numbers.
Print Assumptions by_invariants.
Print Assumptions invariant_app.
Print Assumptions extend.
Print Assumptions first_probe.
Print Assumptions seed_probe.
Print Assumptions basis.
Print Assumptions contextual_exact.
Print Assumptions contextual_dec.
Print Assumptions robust_pair.
