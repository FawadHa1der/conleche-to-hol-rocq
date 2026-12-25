(** All successful outputs at a checked graph site have a direct
    semantic justification in that same source environment. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas StrongTyping PatternConfluence
  EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows WeakHead LabelledProgram CallReader ArrowReader ArrowMachine
  BottomWorld BottomView PrefixMatchBridge SeedTower ComposeData ComposeTable.
From Joint Require PolicyImage BottomProgram BottomNormal BottomRawInfer ComposeCert
  DLeafSimple DLeafMachine DLeafRealize DLeafDecide.
From Front Require HeadDecision.
From Peel Require Expose.
From Slots Require Policy.
From Relay Require Graph GraphCert GraphTrace GraphRun GraphTyped.
Import ComposeCert (invoke).
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma bindings G : slots (ctx G) (length G).
Proof.
  intros i lt. destruct (nth_error G i) as [a|] eqn:found.
  - exists (paint a). exact (@BottomRawInfer.slot G i a found).
  - apply nth_error_None in found. lia.
Qed.

Section Input.
Variables (k:nat) (a:Arrows.tree) (gs:graph) (G:list Arrows.tree) (w:word)
  (t:tm Arrows.tree) (f:nat).
Hypothesis ok:GraphTyped.executes k a gs G w t f.
Let env:=Graph.rows k a gs.
Let d:=pay (scores gs) w.
Let good:=proj1 (proj1 (@GraphTyped.exact k a gs G w t f) ok).
Let vis:=proj1 (proj2 (proj1 (@GraphTyped.exact k a gs G w t f) ok)).
Let ty:=proj2 (proj2 (proj2 (proj1 (@GraphTyped.exact k a gs G w t f) ok))).
Let scope:=DLeafMachine.scope ty.
Let pg:program (ctx G) (body t):=
  ex_intro _ (length G) (ex_intro _ bottom (ex_intro _ t (conj (@bindings G) (conj scope eq_refl)))).
Local Abbreviation returns y := (exists fuel,whnf fuel env [] (ctx G) (calls w (body t))=Accept y).

Theorem success : (exists y,returns y) <-> d<normal_whnf_rounds.
Proof.
  destruct (@GraphRun.path k gs w good vis) as (ds & len & hit).
  assert (done:wh_halts (forget t)) by exact (@DLeafRealize.normal bit G t a ty).
  pose proof (@GraphRun.halts k a gs _ ds (ctx G) [] t (hit a) pg) as calc.
  rewrite Policy.external,len in calc.
  split.
  - intros (y & n & yes). exact (proj1 (proj1 calc (ex_intro _ n (ex_intro _ y yes)))).
  - intro fits. destruct (proj2 calc (conj fits done)) as (n & y & yes). now exists y,n.
Qed.

Theorem output y : returns y <->
  d<normal_whnf_rounds /\ exists fuel,whnf fuel env [] (ctx G) (body t)=Accept y.
Proof.
  destruct (@GraphRun.path k gs w good vis) as (ds & len & hit).
  pose proof (proj1 (@HeadDecision.finite_iff _ _ _ _) (hit a)) as [route _].
  pose proof (@Expose.image (GraphRun.plan k a gs) [] (ctx G) _ _ ds y pg route
    (BottomRawInfer.support _ _)) as eq.
  rewrite len in eq.
  rewrite (@ArrowMachine.public_result env [] (ctx G) _ y pg (BottomRawInfer.support _ _)).
  fold d in eq. unfold PolicyImage.image in eq. rewrite <-eq. split;intros [n run];exists n.
  - rewrite <-(@GraphRun.replace k a gs _ ds (ctx G) [] _ n (hit a) pg),Policy.external. exact run.
  - unfold env. rewrite <-Policy.external,(@GraphRun.replace k a gs _ ds (ctx G) [] _ n (hit a) pg).
    exact run.
Qed.

Theorem image E pat z :
  (exists y,returns y /\ read [] (length G) y=Some z) <->
  d<normal_whnf_rounds /\
  VWHRedS E 0 pat (telescope G) (labelled B t) z /\ VWHNF E 0 pat (telescope G) z.
Proof.
  rewrite <-(@project_result env [] (ctx G) _ _ _ t E 0 pat (telescope G) z
    (@bindings G) scope (readable [] _)).
  split.
  - intros (y & yes & parsed). apply output in yes as [fits [fuel run]].
    exact (conj fits (ex_intro _ fuel (ex_intro _ y (conj run parsed)))).
  - intros [fits (fuel & y & run & parsed)]. exists y. split;[|exact parsed].
    exact (proj2 (@output y) (conj fits (ex_intro _ fuel run))).
Qed.

Theorem preserves tr E y : certified env tr E -> returns y ->
  exists u,y=body u /\ read [] (length G) y=Some (labelled B u) /\
    typed (DLeafSimple.compatible bit) G u a /\
    VIsDefEq E 0 (telescope G) (invoke w (labelled B t)) (labelled B u) (A a) /\
    forall pat,VWHNF E 0 pat (telescope G) (labelled B u).
Proof.
  intros state yes. apply output in yes as [_ [fuel run]].
  pose proof (VEnvDeclsWF_to_VEnvWF (history state)) as wf.
  pose proof (@BottomProgram.sound E wf 0 G t a ty) as start.
  destruct (@BottomNormal.preserves E wf (safe state) 0 G t env [] (ctx G) fuel y
    (@bindings G) (ex_intro _ _ start) run) as (u & written & parsed & _ & eq & done).
  pose proof (eq _ start) as final.
  exists u. split;[exact written|]. split;[exact parsed|]. split.
  - exact (proj1 (@BottomProgram.exact_type E wf (safe state) 0 G u a) (VIsDefEq_refl_r final)).
  - split;[|intro pat;exact (proj2 (done pat))].
    exact (VDF_trans (@GraphTrace.forwards k a gs E G tr state w _ vis start) final).
Qed.
End Input.

Print Assumptions bindings.
Print Assumptions success.
Print Assumptions output.
Print Assumptions image.
Print Assumptions preserves.
