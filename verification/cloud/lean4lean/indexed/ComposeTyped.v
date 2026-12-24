(** A checked local input to a forwarding graph terminates as soon as
    the graph's own round budget fits. Every returned expression is
    local again. It has a labelled weak-head trace from the argument
    and exact public rechecking and conversion prices. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory
  InjectivityPreservation.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream MotiveDeclHistory
  SeedTower ComposeData ComposeTable.
From Joint Require BottomAdmit BottomHistory SeedAdmit SeedDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From LeanPort Require Import EagerPolicy WhnfPolicy.
From Joint Require Import ComposeCert ComposeImage.
From Joint Require ComposeEquation ArrowMachine PolicyPublic LinkedTrace
  SpineInfer SpineType SpineEqual BottomCheck BottomCost BottomPublic.

Lemma same a w t :
  SpineInfer.readback (edges a w) t=invoke w (labelled B t).
Proof. induction w;[reflexivity|]. cbn [invoke]. rewrite <-IHw. reflexivity. Qed.

Lemma normal a gs G w t y :
  (exists f,whnf f (table a gs) [] (ctx G) (calls w (body t))=Accept y) <->
  returns NormalReduction (table a gs) [] (ctx G) (calls w (body t)) y.
Proof.
  split;intros [[|f] yes];try discriminate;exists (S f);
    unfold whnf in *;rewrite ComposeImage.supported in *;assumption.
Qed.

Definition stable a gs E G w t y :=
  exists u, y=body u /\ Arrows.scoped (length G) u /\
    VIsDefEq E 0 (telescope G) (invoke w (labelled B t)) (labelled B u) (A a) /\
    (forall pat, VWHRedS E 0 pat (telescope G) (labelled B t) (labelled B u) /\
                 VWHNF E 0 pat (telescope G) (labelled B u)) /\
    forall n,
      (check n (table a gs) [] (ctx G) y (paint a)=Accept tt <->
        BottomCheck.price (BottomCost.analyze G u) a<=n) /\
      (check_defeq n (table a gs) [] (ctx G) (calls w (body t)) y=Accept tt <->
        fst (SpineEqual.forecast G (edges a w) t [] u)<=n).

Definition behavior a gs E G w t :=
  ((exists f y,whnf f (table a gs) [] (ctx G) (calls w (body t))=Accept y) <->
    room NormalReduction gs w) /\
  (forall f y,whnf f (table a gs) [] (ctx G) (calls w (body t))=Accept y ->
    stable a gs E G w t y) /\
  forall mode,
    ((exists y,returns mode (table a gs) [] (ctx G) (calls w (body t)) y) <->
      room mode gs w) /\
    (forall y,returns mode (table a gs) [] (ctx G) (calls w (body t)) y ->
      stable a gs E G w t y).

Section Checked.
Variables (a:Arrows.tree) (gs:graph) (tr:list VDecl) (E:VEnv) (G:list Arrows.tree).
Hypothesis state:certified (table a gs) tr E.
Let g:=telescope G.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).

Lemma from_local t n : check n (table a gs) [] (ctx G) (body t) (paint a)=Accept tt ->
  VHasType E 0 g (labelled B t) (A a).
Proof. intro yes. exact (proj2 (proj1 (@BottomPublic.checking (table a gs) E wf (safe state) 0 G t a n) yes)). Qed.

Lemma from_call w t n : below (length gs) w ->
  check n (table a gs) [] (ctx G) (calls w (body t)) (paint a)=Accept tt ->
  VHasType E 0 g (labelled B t) (A a).
Proof.
  intro bounded. rewrite (spine a),(@SpineType.checking _ tr E state _ G t a n
    (@ComposeTable.found a gs w bounded)).
  intros [_ ty]. clear n. induction w as [|i w ih];[exact ty|].
  inversion bounded as [|? ? lt rest];subst.
  apply ih;[exact rest|].
  pose proof (@SpineType.lookup _ tr E G _ state (@ComposeTable.found a gs (i::w) bounded)) as all.
  exact (@SpineType.argument E wf (safe state) 0 G (edge a i) (edges a w) t
    (Forall_inv all) (ex_intro _ _ ty)).
Qed.

Lemma preserve w t y : below (length gs) w ->
  VHasType E 0 g (labelled B t) (A a) ->
  PolicyImage.image (body t) y -> stable a gs E G w t y.
Proof.
  intros bounded ty img.
  pose proof (@ComposeEquation.forwards a gs E G tr state w _ bounded ty) as eq.
  destruct (@LinkedTrace.local_image _ tr E G state t _ _ y eq img)
    as (u & -> & red & path).
  exists u. split;[reflexivity|]. split.
  - exact (proj1 (@LinkedTrace.terminates _ tr E G state u (ex_intro _ _ (VIsDefEq_refl_r red)))).
  - split;[exact red|]. split;[exact path|]. intro n. split.
    + rewrite (@BottomPublic.checking (table a gs) E wf (safe state) 0 G u a n).
      split;[tauto|intro le;exact (conj le (VIsDefEq_refl_r red))].
    + rewrite (spine a). change (body u) with (SpineInfer.term [] u).
      rewrite (@SpineEqual.equality _ tr E state G _ t [] u n
        (@ComposeTable.found a gs w bounded) (Forall_nil _)),same.
      split;[tauto|intro le;split;[exact le|now exists (A a)]].
Qed.

Theorem typed w t : below (length gs) w ->
  VHasType E 0 g (labelled B t) (A a) ->
  behavior a gs E G w t.
Proof.
  intros bounded ty.
  destruct (@LinkedTrace.terminates _ tr E G state t (ex_intro _ _ ty)) as [sc halts].
  assert (pg:ArrowMachine.program (ctx G) (body t))
    by (exists (length G),bottom,t;auto using PolicyPublic.bindings).
  assert (ok:ComposeData.valid gs)
    by (apply (proj1 (ComposeCert.cert a gs));now exists tr,E).
  assert (methods:forall mode,
    ((exists y,returns mode (table a gs) [] (ctx G) (calls w (body t)) y) <->
      room mode gs w) /\
    (forall y,returns mode (table a gs) [] (ctx G) (calls w (body t)) y ->
      stable a gs E G w t y)).
  { intro mode. split.
    - rewrite (@ComposeImage.halts mode [] (ctx G) a gs w t ok bounded pg). tauto.
    - intros y. rewrite (@ComposeImage.image mode [] (ctx G) a gs w (body t) y ok bounded pg).
      intros [_ img]. exact (@preserve w t y bounded ty img). }
  destruct (methods NormalReduction) as [price post].
  split.
  - rewrite <-price. split.
    + intros [f [y hit]]. exists y. apply normal. now exists f.
    + intros [y hit]. apply normal in hit as [f yes]. now exists f,y.
  - split;[|exact methods]. intros f y hit. apply post,normal. now exists f.
Qed.

Theorem checked_local w t n : below (length gs) w ->
  check n (table a gs) [] (ctx G) (body t) (paint a)=Accept tt ->
  behavior a gs E G w t.
Proof. intros bounded yes. exact (@typed w t bounded (@from_local t n yes)). Qed.

Theorem checked_call w t n : below (length gs) w ->
  check n (table a gs) [] (ctx G) (calls w (body t)) (paint a)=Accept tt ->
  behavior a gs E G w t.
Proof. intros bounded yes. exact (@typed w t bounded (@from_call w t n bounded yes)). Qed.
End Checked.

Print Assumptions same.
Print Assumptions normal.
Print Assumptions from_local.
Print Assumptions from_call.
Print Assumptions preserve.
Print Assumptions typed.
Print Assumptions checked_local.
Print Assumptions checked_call.
