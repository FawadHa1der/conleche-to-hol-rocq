(** Reflect active termination through a forced major. Accessibility
    permits extracting a finite head computation constructively, even
    before knowing which subtree the evaluator will take. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader ArrowReader ArrowMachine TwinStep TwinCore
  BodyChecks Arrows WeakHead LabelledProgram.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import ExecutableIota NestedCore NestedPlan MixedReflect
  LimitDecl LimitGate TwinTyped SwitchKey SwitchTree SwitchImage ReadSubWhnf DecisionPaint.
From Joint Require Reopen.
From Joint Require Import DecisionCost.
From Joint Require Import ReadSubBeta JointPatterns JointNormal JointRest
  JointRoute JointPublic DecisionTree.

Definition accessible := Acc (fun y x => move ds x y).

Lemma descend f : JointPatterns.demand ds f ->
  forall z, accessible (VApp f z) -> accessible z.
Proof.
  intros req z acc. remember (VApp f z) as x. revert z Heqx.
  induction acc as [x _ ih]. intros z ->. constructor. intros y h.
  exact (ih (VApp f y) (arg req h) y eq_refl).
Qed.

Lemma progress t : (exists u, labelled_wh t u) \/ (forall z, ~wh_step (forget t) z).
Proof.
  induction t as [i|a h ih|x ih y jh];try solve [right;intros z h0;inversion h0].
  destruct ih as [[u step]|nf].
  - left. exists (app u y). now apply labelled_spine.
  - destruct x;try solve [right;intros z s;inversion s;subst;eapply nf;eassumption].
    left. eexists. apply labelled_head.
Qed.

Lemma recover (E:VEnv) ps d p X : accessible X -> forall t, read ps d (test p t) = Some X ->
  exists u, ends t u.
Proof.
  induction 1 as [X _ ih]. intros t rx. destruct (progress t) as [[v step]|nf].
  - destruct (@raw_read ps d E 0 [] (rules ds) _ _ (test_step p step) X rx)
      as [Y [ry h]].
    destruct (ih Y (proj1 (JointPatterns.shape _ _ _ _ _ _) h) v ry) as [u [r nf]].
    exists u. exact (conj (VRTC_head step r) nf).
  - exists t. exact (conj VRTC_rfl nf).
Qed.

Definition literal e := match read [] 0 e with Some X => X | None => VBVar 0 end.
Definition force L R := binary [VLSucc VLZero] (literal select) L R (literal (branch_index true)).
Lemma shape ps d l r t L R T :
  read ps d l = Some L -> read ps d r = Some R -> read ps d t = Some T ->
  read ps d (branch t l r) = Some (VApp (force L R) T).
Proof.
  intros rl rr rt. cbn [branch TwinStep.call read]. now rewrite rl,rr,rt.
Qed.

Lemma tag p u b : answer u = Some b -> test p u = TwinStep.ctor b one.
Proof. destruct u;try discriminate. injection 1 as <-. reflexivity. Qed.

Lemma route (E:VEnv) ps d p t u b X L R :
  read ps d (test p t) = Some X -> ends t u -> answer u = Some b ->
  path ds (VApp (force L R) X) (side b L R).
Proof.
  intros rd [r nf] choice.
  assert (raws : VRTClosure raw (test p t) (TwinStep.ctor b one)).
  { rewrite test_image. exists u. split;[assumption|symmetry;now apply tag]. }
  destruct (@raw_reads ps d E 0 [] (rules ds) _ _ raws X rd) as [Y [ry link]].
  assert (out : Y = atom b [VLSucc VLZero]) by (destruct b;injection ry;auto).
  subst Y. refine (VRTC_tail _ (second _ _ _ _ _ b [VLSucc VLZero] twin)).
  exact (forced (twin_demand _ _ _ _ _ twin) (proj1 (paths _ _ _ _ _ _) link)).
Qed.

Section Equivalence.
Context {ps:list name} {g:Syntax.context} {d:nat} {p:nat -> expr} {q:nat -> VExpr}
  (loc:slots g d) (rd:reads ps d p q).

Theorem reflect (E:VEnv) a : valid d a -> forall X Y,
  read ps d (compile p a) = Some X -> path ds X Y -> still ds Y -> terminates a.
Proof.
  induction a as [m|t l ih r jh]; intros ok X Y rx run nf.
  - destruct (proj2 (@SwitchImage.active ps g d p q m loc rd ok E 0 [] X Y rx)
      (conj (proj2 (paths _ _ _ _ _ _) run) (proj2 (normal _ _ _ _ _) nf))) as [f [z [h _]]].
    constructor. apply (proj1 (@SwitchImage.halts ps g d p q m loc rd ok)). now exists f,z.
  - destruct ok as [_ [vl vr]].
    destruct (DecisionTree.readable rd vl) as [L rl],(DecisionTree.readable rd vr) as [R rr].
    destruct (@paint_read ps t 0 d p q rd (Nat.le_0_l d)) as [T rt].
    cbn [compile] in rx. rewrite (shape rl rr (t:=test p t) rt) in rx. injection rx as <-.
    destruct (termination run nf) as [acc tail].
    destruct (@recover E ps d p T (descend (twin_demand _ _ _ _ _ twin) acc) t rt)
      as [u endpt].
    destruct (answer u) as [b|] eqn:choice.
    + apply (@hit t l r u b endpt choice).
      pose proof (tail _ (@route E ps d p t u b T L R rt endpt choice)) as after.
      destruct b;[exact (ih vl L Y rl after nf)|exact (jh vr R Y rr after nf)].
    + exact (@miss t l r u endpt choice).
Qed.
End Equivalence.

Theorem active ps g d p q a X E U G :
  slots g d -> reads ps d p q -> valid d a -> read ps d (compile p a) = Some X ->
  ((exists f y, whnf f ds ps g (compile p a) = Accept y) <->
    exists Z, VWHRedS E U (rules ds) G X Z /\ VWHNF E U (rules ds) G Z).
Proof.
  intros local rd ok rx. split.
  - intros [f [y run]].
    destruct BodyChecks.checked as (_ & _ & _ & tr & D & _ & state & form & _).
    destruct (@JointPublic.public ds tr D form state (MixedLookup.with_direct state eq_refl)
      ps g d _ X f y local rx run) as (m & Y & Z & _ & _ & ry & _ & all).
    destruct (all G) as (start & rest & nf & _).
    exists Z. rewrite paths,normal.
    split;[|exact (proj1 (normal _ _ _ _ _) nf)].
    exact (VRTC_trans (proj1 (paths _ _ _ _ _ _) start) (proj1 (paths _ _ _ _ _ _) rest)).
  - intros [Z [run nf]]. apply (proj2 (DecisionTree.halts local rd ok)).
    exact (@reflect ps g d p q local rd E a ok X Z rx
      (proj1 (paths _ _ _ _ _ _) run) (proj1 (normal _ _ _ _ _) nf)).
Qed.

Print Assumptions descend.
Print Assumptions progress.
Print Assumptions recover.
Print Assumptions shape.
Print Assumptions tag.
Print Assumptions route.
Print Assumptions reflect.
Print Assumptions active.
