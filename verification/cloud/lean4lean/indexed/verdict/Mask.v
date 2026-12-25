(** The first rejection can have an arbitrary prescribed delay while
    the residual program is unconstrained. A failed argument is ignored
    by a lambda, then the second argument is returned in the same batch. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction LabelledProgram BottomWorld BottomView
  ArrowReader ArrowMachine AtomCost Spectrum.
From Joint Require AtomView ShapeBase BottomCompare BottomCost BottomInfer BottomCheck BottomRawInfer.
From Canopy Require Cases Machine.
From Verdict Require Check.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition a:=leaf 0.
Fixpoint right n:=match n with 0=>a | S i=>arr a (right i) end.
Definition bad n:=lam a (Arrows.app (lam (arr (right n) a) (var 0)) (var 0)).
Definition ignore:=lam a (lam a (var 0)).
Definition wrap n t:=Arrows.app (Arrows.app ignore (bad n)) t.

Lemma depth n : ShapeBase.right_depth (AtomView.shape (right n))=n.
Proof. induction n;[reflexivity|exact (f_equal S IHn)]. Qed.

Lemma wrong n G : BottomCost.analyze G (bad n)=(4+n,fails TypeMismatch).
Proof.
  unfold bad. cbn [BottomCost.analyze BottomCost.apply_cost BottomCost.supplied bind_cost nth_error fst snd].
  destruct (BottomCompare.same _ _) eqn:m;[apply BottomCompare.agrees in m;discriminate|].
  change (BottomCompare.bill (arr (right n) a) a) with (4+ShapeBase.right_depth (AtomView.shape (right n))).
  now rewrite depth.
Qed.

Theorem first n G t : BottomCost.analyze G (wrap n t)=(4+n,fails TypeMismatch).
Proof.
  unfold wrap. cbn [BottomCost.analyze]. rewrite wrong. reflexivity.
Qed.

Definition result {X:Type} n f : Syntax.result X :=
  if 5+n<=?f then Reject TypeMismatch else Decline OutOfFuel.

Theorem public n env G t T f :
  infer f env [] (ctx G) (body (wrap n t))=result n f /\
  check f env [] (ctx G) (body (wrap n t)) (paint T)=result n f.
Proof.
  rewrite BottomInfer.public,BottomCheck.public,first. split;reflexivity.
Qed.

Lemma live n G t : Arrows.scoped G (wrap n t) <-> Arrows.scoped G t.
Proof. unfold wrap,ignore,bad. cbn [Arrows.scoped]. intuition lia. Qed.

Theorem costs n env ps g G t f : slots g G -> Arrows.scoped G t ->
  whnf (S f) env ps g (body (wrap n t))=whnf f env ps g (body t).
Proof.
  intros sg sc.
  assert (pg:program g (body t)) by (exists G,bottom,t;auto).
  assert (pw:program g (body (wrap n t))).
  { exists G,bottom,(wrap n t). split;[assumption|]. split;[now apply live|reflexivity]. }
  rewrite (@public_core env ps g _ _ pw (BottomRawInfer.support _ _)),
    (@public_core env ps g _ _ pg (BottomRawInfer.support _ _)).
  change (body (wrap n t)) with (core_apps
    (ELam NameAnon BDefault (paint a) (ELam NameAnon BDefault (paint a) (EBVar 0)))
    [body (bad n);body t]).
  rewrite apply_batch. reflexivity.
Qed.

Theorem answers n env ps g G t y : slots g G -> Arrows.scoped G t ->
  ((exists f,whnf f env ps g (body (wrap n t))=Accept y) <->
   (exists f,whnf f env ps g (body t)=Accept y)).
Proof.
  intros sg sc. split.
  - intros [[|f] ok];[discriminate|]. exists f. now rewrite <-(@costs n env ps g G t f sg sc).
  - intros [f ok]. exists (S f). now rewrite (@costs n env ps g G t f sg sc).
Qed.

Theorem level F high n U G t T : Cases.regime F high ->
  (Machine.reads_at F U [] G (wrap n t) T <-> at_number F 1 /\ Arrows.scoped (length G) t).
Proof.
  intro h. assert (no:~Check.accepts [] G (wrap n t) T).
  { intros (f&yes). rewrite (proj2 (public n [] G t T f)) in yes.
    unfold result in yes. now destruct (5+n<=?f). }
  pose proof (@Check.missing F high h U [] G (wrap n t) T) as iff.
  rewrite live,<-(@Check.eventual [] G (wrap n t) T) in iff. tauto.
Qed.

Print Assumptions depth.
Print Assumptions wrong.
Print Assumptions first.
Print Assumptions public.
Print Assumptions live.
Print Assumptions costs.
Print Assumptions answers.
Print Assumptions level.
