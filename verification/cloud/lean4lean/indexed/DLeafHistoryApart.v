(** Fix the header and vary the shape inside the proposed body.
    A mismatch in shape alone is enough to invalidate a history,
    even when the body itself has the type of its own shape. *)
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
From Joint Require Import DLeafHistory.
From Joint Require MotiveDeclFuture MotiveDeclOpaque TwinTyped.

From Joint Require Import DLeafApart.

Definition put s x d t k c j b :=
  entry s BodyChecks.fresh [] (statement x d) (gate t k c j b) :: ds.

Lemma validate s x d t k c j b : s <> assumption ->
  (realizable (put s x d t k c j b) <-> t = x /\ c = b /\ c = d).
Proof.
  intro val.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  unfold put.
  rewrite (history_iff state MotiveDeclOpaque.available (header_read x d) (term_read t k c j b) val).
  exact (cross_type formed state t x k c j b d).
Qed.

Lemma certify s x d t k c j b : s <> assumption ->
  (certifiable (put s x d t k c j b) <-> t = x /\ c = b /\ c = d).
Proof.
  intro val.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  unfold put.
  rewrite (certificate_iff state MotiveDeclOpaque.available (header_read x d) (term_read t k c j b) val).
  exact (cross_type formed state t x k c j b d).
Qed.

Definition extend p x d t k c j b := p ++ put opaque x d t k c j b.
Definition after p x k c j b d := p ++ candidate opaque x k c j b d.
Definition reaches env F := exists tr, certified env tr F.

Arguments validate s x d t k c j b _ : clear implicits.
Arguments certify s x d t k c j b _ : clear implicits.

Lemma identical x d t k c j b :
  let a := put opaque x d t k c j b in
  let z := candidate opaque x 0 d 0 d d in
  rebuild a = rebuild z /\ rules a = rules z.
Proof.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & _).
  exact (erase_opaque (n:=BodyChecks.fresh) state (header_read x d)
    (term_read t k c j b) (term_read x 0 d 0 d)).
Qed.

Theorem same_outputs p ts x d t k c j b :
  scan p = Some ts ->
  let a := extend p x d t k c j b in
  let z := after p x 0 d 0 d d in
  map signature a = map signature z /\ rebuild a = rebuild z /\ rules a = rules z.
Proof.
  intros ok a z. split.
  - unfold a,z,extend,after. now rewrite !map_app.
  - destruct (identical x d t k c j b) as [r e]. exact (MotiveDeclFuture.observers ok r e).
Qed.

Theorem classify_shapes p ts x d t k c j b F :
  scan p = Some ts ->
  (reaches (extend p x d t k c j b) F <->
   (t = x /\ c = b /\ c = d) /\ reaches (after p x 0 d 0 d d) F).
Proof.
  intro ok. pose proof (proj1 (identical x d t k c j b)) as eq.
  split.
  - intros [tr full]. split.
    + apply (proj1 (validate opaque x d t k c j b ltac:(discriminate))).
      apply (MotiveDeclFuture.no_repair ok),realize. now exists tr,F.
    + assert (real : realizable (candidate opaque x 0 d 0 d d)).
      { apply (proj2 (good_history opaque x 0 d 0 d d ltac:(discriminate))). auto. }
      exact (MotiveDeclFuture.transport ok eq full real).
  - intros [aligned [tr full]].
    pose proof (proj2 (validate opaque x d t k c j b ltac:(discriminate)) aligned) as real.
    exact (MotiveDeclFuture.transport ok (eq_sym eq) full real).
Qed.

Lemma scan_shape p ts x d t k c j b u k' c' j' b' :
  scan p = Some ts ->
  scan (extend p x d t k c j b) = scan (extend p x d u k' c' j' b') -> t = u.
Proof.
  intros ok eq.
  destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
  unfold extend,put in eq.
  rewrite !(MotiveDeclFuture.scan_append ok),
    (entry_scan opaque BodyChecks.fresh (term_read t k c j b) (header_read x d) (parsed state)),
    (entry_scan opaque BodyChecks.fresh (term_read u k' c' j' b') (header_read x d) (parsed state)) in eq.
  cbn [option_map] in eq. injection eq as e. apply app_inv_head in e.
  assert (z : answer t true = answer u true).
  { unfold result_decl,semantic,term,TwinTyped.spine in e. injection e. intros. unfold answer. f_equal. assumption. }
  apply (fun h => proj1 (proj1 (cross_answer formed state t u true true) h)).
  rewrite z. exact (ex_intro _ _ (intro_answer formed state u true)).
Qed.

Print Assumptions validate.
Print Assumptions certify.
Print Assumptions identical.
Print Assumptions same_outputs.
Print Assumptions classify_shapes.
Print Assumptions scan_shape.
