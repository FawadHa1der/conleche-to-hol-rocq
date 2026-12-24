(** Put the ones of a word in live positions and the zeroes in
    literal positions. At false all calls agree. At true the
    resulting type and even the selected arm recover every bit. *)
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

From Joint Require Import DLeafTrace.
From Joint Require ShapeHistoryWords.

Fixpoint layout (w:list bool) : pattern :=
  match w with
  | [] => bind_cell (literal false)
  | b::xs => product (bind_cell (if b then live else literal false)) (layout xs)
  end.

Fixpoint target (w:list bool) : formula :=
  match w with
  | [] => quantify (point false)
  | b::xs => arrow (quantify (point b)) (target xs)
  end.
Definition zeros n := repeat false n.
Definition output w (b:bool) := if b then w else zeros (length w).

Lemma encode w b : instantiate (layout w) b = target (output w b).
Proof.
  induction w as [|x xs ih];[destruct b;reflexivity|].
  cbn [layout instantiate]. rewrite ih. destruct x,b;reflexivity.
Qed.

Lemma unique w z : target w = target z -> w = z.
Proof.
  revert z. induction w as [|b w ih];intros [|a z];cbn [target];try discriminate;[auto|].
  intro h. injection h as -> same. now rewrite (ih z same).
Qed.

Lemma layout_unique w z : layout w = layout z -> w = z.
Proof.
  intro eq. apply unique. change (target (output w true) = target (output z true)).
  now rewrite <- !encode,eq.
Qed.

Theorem observes tr E w z b d k l j r :
  chunks ds -> certified ds tr E ->
  (VIsDefEqU E 0 [] (term (layout w) k b j b) (term (layout z) l d r d) <->
    output w b = output z d).
Proof.
  intros formed state.
  rewrite (compare_calls formed state),!encode.
  split;[intros [_ [_ eq]];now apply unique|intros ->;auto].
Qed.

Lemma emits w b : arm (layout w) b =
  SwitchKey.lam (emit (target (output w b))) (EBVar 0).
Proof. unfold arm. now rewrite encode. Qed.

Theorem whnf_agrees w z b d k l j :
  (forall f ps g, whnf f ds ps g (gate (layout w) k b j b) =
                  whnf f ds ps g (gate (layout z) l d j d)) <->
  output w b = output z d.
Proof.
  split.
  - intro test. specialize (test (3+j) [] empty_context).
    rewrite !DLeafFamily.ambient in test. unfold NestedCore.timed in test.
    rewrite Nat.leb_refl in test. injection test as e.
    pose proof (emitted (instantiate (layout w) b) 0) as r. rewrite e,emitted in r.
    injection r as h.
    destruct BodyChecks.checked as (_ & _ & _ & tr & E & _ & state & formed & _).
    assert (same : instantiate (layout w) b = instantiate (layout z) d).
    { apply (proj1 (DLeafAlgebra.free formed state _ _ (I:VCtxWF E 0 []))).
      rewrite h. exact (ex_intro _ _ (proposition formed state _ [])). }
    rewrite !encode in same. now apply unique.
  - intros eq f ps g. now rewrite !DLeafFamily.ambient,!emits,eq.
Qed.

Definition sample p u b w := extend p (target u) (layout w) 0 b 0 b.
Definition batch p n u b := map (sample p u b) (ShapeHistoryWords.words n).

Lemma scans p ts n u b : scan p = Some ts ->
  NoDup (map scan (batch p n u b)) /\ length (batch p n u b) = 2^n.
Proof.
  intro ok. unfold batch. split;[|now rewrite length_map,ShapeHistoryWords.count].
  rewrite map_map. apply ShapeHistoryWords.separate. intros w z eq. apply layout_unique.
  exact (scan_pattern ok eq).
Qed.

Theorem validity u b w :
  (realizable (sample [] u b w) <-> output w b = u) /\
  (certifiable (sample [] u b w) <-> output w b = u).
Proof.
  unfold sample,extend. cbn [app].
  rewrite (validate opaque _ _ _ _ _ _ ltac:(discriminate)),
    (certify opaque _ _ _ _ _ _ ltac:(discriminate)),encode.
  split;split;[intros [_ eq];now apply unique|intros ->;auto
    |intros [_ eq];now apply unique|intros ->;auto].
Qed.

Theorem common p ts u d z F :
  scan p = Some ts -> output z d = u -> reaches (sample p u d z) F ->
  VEnvWF F /\ SingletonBridge.sound F /\
  forall w b, let e := sample p u b w in
    map signature e = map signature (sample p u d z) /\
    rules e = rules (sample p u d z) /\ rebuild e = Some F /\ corresponds e F /\
    (realizable e <-> output w b = u) /\ (reaches e F <-> output w b = u).
Proof.
  intros ok good [tr state].
  destruct (recover state) as [built [_ sound]].
  refine (conj (VEnvDeclsWF_to_VEnvWF (history state)) (conj sound _)).
  intros w b e.
  destruct (same_outputs (target u) (layout w) 0 b 0 b (layout z) 0 d 0 d ok)
    as [sg [r rule]].
  assert (equiv : rebuild e = Some F) by (unfold e,sample;now rewrite r).
  refine (conj sg (conj rule (conj equiv (conj (rebuild_exact equiv) _)))).
  assert (necess : realizable e -> output w b = u).
  { intro real. apply (proj1 (proj1 (validity _ _ _))). exact (MotiveDeclFuture.no_repair ok real). }
  assert (suff : output w b = u -> reaches e F).
  { intro match_bit.
    apply (proj2 (@classify p ts (target u) (layout w) 0 b 0 b (layout z) 0 0 d F ok ltac:(now rewrite encode,good))).
    split;[now rewrite encode,match_bit|now exists tr]. }
  split;split;[exact necess| | |exact suff].
  - intro same. destruct (suff same) as [t ct]. apply realize. now exists t,F.
  - intros [t ct]. apply necess,realize. now exists t,F.
Qed.

Theorem ambiguity n :
  let u := zeros n in
  (forall b, NoDup (map scan (batch [] n u b)) /\ length (batch [] n u b) = 2^n) /\
  exists F, VEnvWF F /\ SingletonBridge.sound F /\
    forall w b, length w = n ->
      let e := sample [] u b w in
      rebuild e = Some F /\ corresponds e F /\
      (realizable e <-> b = false \/ w = u) /\ (reaches e F <-> b = false \/ w = u).
Proof.
  intro u. split;[intro b;exact (@scans [] [] n u b eq_refl)|].
  destruct (proj2 (proj2 (validity u true u)) eq_refl) as [tr [F state]].
  destruct (@common [] [] u true u F eq_refl eq_refl (ex_intro _ tr state)) as [wf [sound all]].
  exists F. refine (conj wf (conj sound _)). intros w b len e.
  destruct (all w b) as [_ [_ [reb [corr [valid reach]]]]].
  refine (conj reb (conj corr _)). unfold e. rewrite valid,reach.
  destruct b;unfold output;rewrite ?len;intuition discriminate.
Qed.

Print Assumptions encode.
Print Assumptions unique.
Print Assumptions layout_unique.
Print Assumptions observes.
Print Assumptions emits.
Print Assumptions whnf_agrees.
Print Assumptions scans.
Print Assumptions validity.
Print Assumptions common.
Print Assumptions ambiguity.
