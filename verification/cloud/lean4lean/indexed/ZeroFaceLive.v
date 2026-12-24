(** Visible coordinates are exactly the ones that dominate their own
    value at every valuation. All others leave the origin unchanged
    along the corresponding axis. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum OriginAxis OriginCollapse.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import ZeroFace ZeroFaceBlock.

Fixpoint live (v:VLevel) (i:nat) :=
  match v with
  | VLZero => false
  | VLParam j => i =? j
  | VLSucc u => live u i
  | VLMax a b => live a i || live b i
  | VLIMax a b => (live a i && (0 <? val [] b)) || live b i
  end.

Fixpoint occurs (v:VLevel) (i:nat) :=
  match v with
  | VLZero => false
  | VLParam j => i =? j
  | VLSucc u => occurs u i
  | VLMax a b | VLIMax a b => occurs a i || occurs b i
  end.

Lemma dominates v i : live v i = true -> forall xs, nth i xs 0 <= val xs v.
Proof.
  induction v as [|u ih|a ih b jh|a ih b jh|j];cbn [vlevel_eval live];
    intros h xs;try discriminate.
  - specialize (ih h xs). lia.
  - apply orb_true_iff in h as [m|m];[specialize (ih m xs)|specialize (jh m xs)];lia.
  - unfold vlevel_imax_nat. apply orb_true_iff in h as [m|m].
    + apply andb_true_iff in m as [p q]. apply Nat.ltb_lt in q. specialize (ih p xs).
      assert (nz : val xs b <> 0) by (intro t;apply ZeroFace.zero in t;lia).
      destruct (val xs b);lia.
    + specialize (jh m xs). destruct (val xs b);lia.
  - now apply Nat.eqb_eq in h as ->.
Qed.

Lemma stationary v i : live v i = false -> forall h, val (ray i h) v = val [] v.
Proof.
  induction v as [|u ih|a ih b jh|a ih b jh|j];cbn [vlevel_eval live];intros t h.
  - reflexivity.
  - now rewrite (ih t).
  - apply orb_false_iff in t as [l r]. now rewrite (ih l),(jh r).
  - apply orb_false_iff in t as [l r]. rewrite (jh r).
    apply andb_false_iff in l as [p|p];[now rewrite (ih p)|].
    apply Nat.ltb_ge in p. replace (val [] b) with 0 by lia. reflexivity.
  - rewrite ray_at,Nat.eqb_sym,t. destruct j;reflexivity.
Qed.

Theorem live_exact v i :
  live v i = true <-> forall xs, nth i xs 0 <= val xs v.
Proof.
  split;[apply dominates|]. intro all. destruct (live v i) eqn:p;[reflexivity|].
  specialize (all (ray i (S (val [] v)))).
  rewrite ray_at,Nat.eqb_refl,(@stationary v i p) in all. lia.
Qed.

Lemma large_coordinate U v b xs : vlevel_wf U v -> b + depth v < val xs v ->
  exists i, i < U /\ occurs v i = true /\ b < nth i xs 0.
Proof.
  induction v as [|v ih|p ih q jh|p ih q jh|j];cbn [vlevel_wf vlevel_eval depth occurs];
    intros w h;try lia.
  - apply ih;[assumption|lia].
  - destruct (Nat.lt_ge_cases (b + depth p) (val xs p)).
    + destruct (ih (proj1 w) ltac:(lia)) as [i [m [t a]]]. exists i. now rewrite t.
    + destruct (jh (proj2 w) ltac:(lia)) as [i [m [t a]]]. exists i. rewrite t,orb_true_r. auto.
  - unfold vlevel_imax_nat in h.
    destruct (Nat.lt_ge_cases (b + depth p) (val xs p)).
    + destruct (ih (proj1 w) ltac:(lia)) as [i [m [t a]]]. exists i. now rewrite t.
    + destruct (jh (proj2 w) ltac:(destruct (val xs q);lia)) as [i [m [t a]]].
      exists i. rewrite t,orb_true_r. auto.
  - exists j. rewrite Nat.eqb_refl. auto. lia.
Qed.

Definition clean U u v :=
  forallb (fun i => negb (occurs v i) || live u i || live v i) (seq 0 U).
Definition exitb U u v :=
  existsb (fun i => negb (live u i) && live v i) (seq 0 U).

Lemma route U u v : exitb U u v = true ->
  exists i, i < U /\ forall h, val (ray i h) u = val [] u /\ h <= val (ray i h) v.
Proof.
  unfold exitb. rewrite existsb_exists. intros [i [m t]].
  apply andb_true_iff in t as [p q]. apply negb_true_iff in p. apply in_seq in m.
  exists i. split;[lia|]. intro h. split;[apply stationary,p|].
  pose proof (@dominates v i q (ray i h)) as d. now rewrite ray_at,Nat.eqb_refl in d.
Qed.

Theorem exit_exact U u v : vlevel_wf U v -> clean U u v = true ->
  (exitb U u v = true <-> exists xs, gap u v xs).
Proof.
  intros w c. split.
  - intro y. destruct (@route U u v y) as [i [_ d]].
    exists (ray i (S (val [] u + depth v))). unfold gap.
    specialize (d (S (val [] u + depth v))). lia.
  - intros [xs g]. unfold gap in g.
    destruct (@large_coordinate U v (val xs u) xs w g) as [i [lt [o gt]]].
    assert (m : In i (seq 0 U)) by (apply in_seq;lia).
    unfold clean in c. rewrite forallb_forall in c. specialize (c i m).
    unfold exitb. apply existsb_exists. exists i. split;[exact m|].
    destruct (live u i) eqn:p;[pose proof (@dominates u i p xs);lia|].
    now rewrite o in c.
Qed.

Print Assumptions dominates.
Print Assumptions stationary.
Print Assumptions live_exact.
Print Assumptions large_coordinate.
Print Assumptions route.
Print Assumptions exit_exact.
