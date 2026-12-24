(** Alpha comparison is compatible with the executable reader.
    This statement is one-way. The bounded test can fail on identical
    inputs and the reader discards unsupported syntax. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker SemanticModel.
From Joint Require Import CallReader.
Set Implicit Arguments.
Unset Strict Implicit.

Local Lemma exact_level u : forall v, level_eqb u v = true -> u = v.
Proof.
  induction u; intros v h; destruct v; cbn [level_eqb] in h;
    try discriminate; try reflexivity; try (apply name_eqb_eq in h; now subst);
    try (apply andb_true_iff in h as [p q]); f_equal; auto.
Qed.

Local Lemma exact_levels us : forall vs, list_eqb level_eqb us vs = true -> us = vs.
Proof.
  induction us; intros vs h; destruct vs; cbn [list_eqb] in h;
    try discriminate; try reflexivity.
  apply andb_true_iff in h as [p q]. f_equal; auto using exact_level.
Qed.

Theorem read_eqb_same ps e : forall d x,
  expr_eqb e x = true -> read ps d e = read ps d x.
Proof.
  induction e; intros d x h; destruct x; cbn [expr_eqb] in h; try discriminate;
    cbn [read]; try reflexivity.
  { apply Nat.eqb_eq in h. now subst. }
  { apply exact_level in h. now subst. }
  { apply andb_true_iff in h as [p q].
    apply name_eqb_eq in p. apply exact_levels in q. now subst. }
  all: apply andb_true_iff in h as [p q];
    rewrite (IHe1 d _ p), (IHe2 _ _ q); reflexivity.
Qed.

Lemma read_eqb ps d e x E :
  read ps d e = Some E -> expr_eqb e x = true -> read ps d x = Some E.
Proof. intros h eq. rewrite <- (@read_eqb_same ps e d x eq). exact h. Qed.

Lemma read_alpha ps d e x E :
  read ps d e = Some E -> core_alpha_eq e x = true -> read ps d x = Some E.
Proof.
  intros h eq. eapply read_eqb; [exact h|]. unfold core_alpha_eq in eq.
  destruct (core_alpha 256 e x) as [[] remaining] eqn:q; [|discriminate].
  exact (@core_alpha_sound e 256 x remaining q).
Qed.

Print Assumptions read_eqb_same.
Print Assumptions read_eqb.
Print Assumptions read_alpha.
