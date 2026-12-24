(** Two precise tests of interaction. The installed names in each
    subblock are the original names from the larger block. *)
From Stdlib Require Import List Arith NArith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed
  LabelledProgram Escape LimitDecl FibreLevel JoinLevel MultiDecl
  MultiSpectrum MultiProgram ArrowReader.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition nameG := NameNum nameF 1%N.
Definition starter : entry := (nameF,one).
Definition booster : entry := (nameG,delayed).
Definition shelf : entry := (nameG,floor4).
Definition both := [starter;booster].
Definition capped := [starter;shelf].

Lemma cases :
  valid [starter] /\ valid [booster] /\ valid [shelf] /\ valid both /\ valid capped.
Proof.
  unfold valid, levels, both, capped, starter, booster, shelf.
  repeat first [apply conj | apply NoDup_cons | apply NoDup_nil |
    apply Forall_cons | apply Forall_nil | solve [cbn; intuition discriminate] |
    solve [cbn; lia]].
Qed.

Theorem alone :
  (forall k, at_number (world [starter]) k <-> k <= 1) /\
  (forall k, at_number (world [booster]) k <-> k = 0) /\
  (forall k, at_number (world [shelf]) k <-> k = 0).
Proof.
  destruct cases as [s [b [f _]]].
  split; [|split]; intro k; [rewrite (numbers s)|rewrite (numbers b)|rewrite (numbers f)].
  - change (Nat.leb k 1 = true <-> k <= 1). apply Nat.leb_le.
  - change (Nat.leb k 0 = true <-> k = 0). rewrite Nat.leb_le. lia.
  - change (Nat.leb k 0 = true <-> k = 0). rewrite Nat.leb_le. lia.
Qed.

Theorem finite_boost :
  VEnvDeclsWF [VDInduct (block capped)] (world capped) /\
  (forall k, at_number (world capped) k <-> k <= 4) /\
  ~ numerical (world capped).
Proof.
  destruct cases as [_ [_ [_ [_ ok]]]].
  assert (h : forall k, at_number (world capped) k <-> k <= 4).
  { intro k. rewrite (numbers ok). exact (proj2 (proj2 joint_plateau) k). }
  split; [exact (trace ok)|]. split; [exact h|].
  rewrite (numerical_exact (VEnvDeclsWF_to_VEnvWF (trace ok))).
  intro all. pose proof (proj1 (h 5) (all 5)). lia.
Qed.

Theorem readable_exact rs : valid rs ->
  (readable_programs (world rs) <-> begins rs).
Proof.
  intro ok. rewrite (readable_iff (VEnvDeclsWF_to_VEnvWF (trace ok))).
  exact (identity_exact ok).
Qed.

Theorem numerical_boost :
  VEnvDeclsWF [VDInduct (block both)] (world both) /\
  numerical (world both) /\ ~ collapsed (world both) /\
  ~ equal_selectors (world both) 1 a /\
  readable_programs (world both) /\
  ~ DefEqInjectivity (world both) /\ ~ HeadPreserves (world both).
Proof.
  destruct cases as [_ [_ [_ [ok _]]]].
  assert (pos : begins both) by (exists one; split; [left; reflexivity|exact (le_n 1)]).
  destruct (breaks_preservation ok pos) as [bad [_ escape]].
  split; [exact (trace ok)|]. split.
  - apply (proj2 (numerical_iff ok)). exact (proj1 (proj2 (proj2 (proj2 joint_growth)))).
  - exact (conj (not_total ok) (conj (no_symbolic ok)
      (conj (proj2 (readable_exact ok) pos) (conj bad escape)))).
Qed.

Theorem at_least_two :
  forall ss, incl ss both -> length ss <= 1 -> valid ss ->
  at_number (world both) 2 /\ ~ at_number (world ss) 2.
Proof.
  intros ss sub size ok. split.
  - exact (proj1 (numerical_exact (VEnvDeclsWF_to_VEnvWF (proj1 numerical_boost)))
      (proj1 (proj2 numerical_boost)) 2).
  - destruct ss as [|r [|q rest]]; [rewrite (numbers ok);discriminate| |cbn in size;lia].
    destruct (sub r (or_introl eq_refl)) as [<-|[<-|[]]];
      rewrite (numbers ok); discriminate.
Qed.

Print Assumptions cases.
Print Assumptions alone.
Print Assumptions finite_boost.
Print Assumptions readable_exact.
Print Assumptions numerical_boost.
Print Assumptions at_least_two.
