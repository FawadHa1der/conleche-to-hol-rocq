(** Complete history criterion. Opaque erasure at a fixed header
    forgets the entire pattern. A scan preserves both endpoint arms
    and therefore the pattern, even after a readable continuation. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader PrefixMatchReplay PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream PureMoreTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import LimitGate BodyChecks ShapeBase DLeafBase DLeafDecl DLeafExact
  MotiveDeclHistory.

From Joint Require MotiveDeclFuture MotiveDeclOpaque TwinTyped.

From Joint Require Import DLeafAlgebra DLeafPattern DLeafFamily DLeafTyping.

Definition put s x t k c j b :=
  entry s BodyChecks.fresh [] (statement x) (DLeafFamily.gate t k c j b) :: ds.
Definition extend p x t k c j b := p ++ put opaque x t k c j b.
Definition reaches env F := exists tr, certified env tr F.

Theorem validate s x t k c j b : s <> assumption ->
  (realizable (put s x t k c j b) <-> c = b /\ instantiate t b = x).
Proof.
  intro val.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  unfold put.
  rewrite (history_iff state MotiveDeclOpaque.available (header_read x) (term_read t k c j b) val).
  exact (cross_type formed state t x k c j b).
Qed.

Theorem certify s x t k c j b : s <> assumption ->
  (certifiable (put s x t k c j b) <-> c = b /\ instantiate t b = x).
Proof.
  intro val.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  unfold put.
  rewrite (certificate_iff state MotiveDeclOpaque.available (header_read x) (term_read t k c j b) val).
  exact (cross_type formed state t x k c j b).
Qed.

Arguments validate s x t k c j b _ : clear implicits.
Arguments certify s x t k c j b _ : clear implicits.

Lemma identical x t k c j b u l a r d :
  let z := put opaque x t k c j b in
  let w := put opaque x u l a r d in
  rebuild z = rebuild w /\ rules z = rules w.
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & _).
  exact (erase_opaque (n:=BodyChecks.fresh) state (header_read x)
    (term_read t k c j b) (term_read u l a r d)).
Qed.

Theorem same_outputs p ts x t k c j b u l a r d :
  scan p = Some ts ->
  let z := extend p x t k c j b in
  let w := extend p x u l a r d in
  map signature z = map signature w /\ rebuild z = rebuild w /\ rules z = rules w.
Proof.
  intros ok z w. split.
  - unfold z,w,extend. now rewrite !map_app.
  - destruct (identical x t k c j b u l a r d) as [q e].
    exact (MotiveDeclFuture.observers ok q e).
Qed.

Theorem classify p ts x t k c j b u l r d F :
  scan p = Some ts ->
  instantiate u d = x ->
  (reaches (extend p x t k c j b) F <->
    (c = b /\ instantiate t b = x) /\ reaches (extend p x u l d r d) F).
Proof.
  intros ok good. pose proof (proj1 (identical x t k c j b u l d r d)) as eq.
  split.
  - intros [tr full]. split.
    + apply (proj1 (validate opaque x t k c j b ltac:(discriminate))).
      apply (MotiveDeclFuture.no_repair ok),realize. now exists tr,F.
    + assert (real : realizable (put opaque x u l d r d)).
      { apply (proj2 (validate opaque x u l d r d ltac:(discriminate))). auto. }
      exact (MotiveDeclFuture.transport ok eq full real).
  - intros [aligned [tr full]].
    pose proof (proj2 (validate opaque x t k c j b ltac:(discriminate)) aligned) as real.
    exact (MotiveDeclFuture.transport ok (eq_sym eq) full real).
Qed.

Theorem scan_pattern p ts x t k c j b u l a r d :
  scan p = Some ts ->
  scan (extend p x t k c j b) = scan (extend p x u l a r d) -> t = u.
Proof.
  intros ok eq.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  unfold extend,put in eq.
  rewrite !(MotiveDeclFuture.scan_append ok),
    (entry_scan opaque BodyChecks.fresh (term_read t k c j b) (header_read x) (parsed state)),
    (entry_scan opaque BodyChecks.fresh (term_read u l a r d) (header_read x) (parsed state)) in eq.
  cbn [option_map] in eq. injection eq as e. apply app_inv_head in e.
  apply (proj1 (distinguish t u formed state)).
  unfold result_decl,semantic,term,TwinTyped.spine in e. injection e.
  intros. split;unfold answer;f_equal;assumption.
Qed.

Print Assumptions validate.
Print Assumptions certify.
Print Assumptions identical.
Print Assumptions same_outputs.
Print Assumptions classify.
Print Assumptions scan_pattern.
