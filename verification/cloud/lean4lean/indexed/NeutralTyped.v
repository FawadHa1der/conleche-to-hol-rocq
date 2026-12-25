(** Match the executable residual to an exact-length delta/beta trace
    under a certified environment. A successful public call check
    supplies the input typing, even when the residual is nonempty. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory
  InjectivityPreservation EagerPolicy WhnfPolicy.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream MotiveDeclHistory
  SeedTower ComposeData PickTable PickCert NeutralRead NeutralCost.
From Joint Require BottomCheck SeedDelta ComposeCert PickTyped PickEquation LinkedTrace
  SpineType SpineEqual SpineInfer PolicyPublic ArrowMachine NeutralRun.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma glue ns u w x : invoke ns (u++w) x=invoke ns u (invoke ns w x).
Proof. induction u;[reflexivity|]. cbn [List.app invoke]. now rewrite IHu. Qed.

Section Fixed.
Variables (ns:list name) (a:Arrows.tree) (env:environment).
Local Abbreviation known w := (Forall (SpineInfer.found env) (edges ns a w)).

Lemma expand i w u : known (i::w) -> known u -> known (u++w).
Proof.
  intros src head. unfold edges. rewrite map_app. apply Forall_app.
  split;[exact head|exact (Forall_inv_tail src)].
Qed.
Lemma residual w d r : path ns a env w d r -> known w -> known r.
Proof.
  induction 1 as [|i w hit|i w u d r hit ok prev ih];intro src;try assumption.
  apply ih. exact (expand src ok).
Qed.

Variables (tr:list VDecl) (E:VEnv) (G:list Arrows.tree).
Hypothesis parts:chunks env.
Hypothesis state:certified env tr E.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).

Lemma typed H w x : known w -> VHasType E 0 (telescope H) x (A a) ->
  VHasType E 0 (telescope H) (invoke ns w x) (A a).
Proof.
  intros see ty. pose proof (@SpineType.lookup env tr E H _ state see) as all.
  clear see. induction w as [|i w ih];[exact ty|].
  pose proof (Forall_inv all) as op.
  change (VHasType E 0 (telescope H) (VConst (at_name ns i) []) (A (arr a a))) in op.
  rewrite fork in op. pose proof (VHasType_app op (ih (Forall_inv_tail all))) as ok.
  now rewrite fixed in ok.
Qed.

Theorem trace w d r x : path ns a env w d r -> known w ->
  VHasType E 0 (telescope G) x (A a) ->
  PickEquation.trace ns a env E G d (invoke ns w x) (invoke ns r x).
Proof.
  induction 1 as [|i w hit|i w u d r hit ok prev ih];intros src ty.
  - apply PickEquation.stop;exact ty.
  - apply PickEquation.stop;exact (typed src ty).
  - specialize (ih (expand src ok) ty). rewrite glue in ih.
    eapply (@PickEquation.unroll ns a env E G parts tr state i u).
    + apply (@typed (a::G) u _ ok);apply ComposeCert.variable.
    + exact hit.
    + exact (@typed G w x (Forall_inv_tail src) ty).
    + exact ih.
Qed.

Lemma argument w t n : known w ->
  check n env [] (ctx G) (calls ns w (body t)) (paint a)=Accept tt ->
  VHasType E 0 (telescope G) (labelled B t) (A a).
Proof.
  intro see. rewrite (spine ns a),(@SpineType.checking _ tr E state _ G t a n see).
  intros [_ ty]. clear n. induction w as [|i w ih];[exact ty|].
  apply ih;[exact (Forall_inv_tail see)|].
  pose proof (@SpineType.lookup _ tr E G _ state see) as all.
  exact (@SpineType.argument E wf (safe state) 0 G (edge ns a i) (edges ns a w) t
    (Forall_inv all) (ex_intro _ _ ty)).
Qed.

Definition prices w t r :=
  forall f,
    (check f env [] (ctx G) (calls ns r (body t)) (paint a)=Accept tt <->
      BottomCheck.price (SpineInfer.cost (edges ns a r) G t) a<=f) /\
    (check_defeq f env [] (ctx G) (calls ns w (body t)) (calls ns r (body t))=Accept tt <->
      fst (SpineEqual.forecast G (edges ns a w) t (edges ns a r) t)<=f).

Theorem checked xs w d r t n :
  accept ns a env=Some xs -> below (length xs) w -> plan (costs xs) w=(d,r) ->
  check n env [] (ctx G) (calls ns w (body t)) (paint a)=Accept tt ->
  PickEquation.trace ns a env E G d (invoke ns w (labelled B t)) (invoke ns r (labelled B t)) /\
  prices w t r /\
  (forall mode f,
    whnf_method (checker_mode mode (S f) env []) (ctx G) (calls ns w (body t))=
    NeutralRun.result_at ns env [] (ctx G) (body t) d r (whnf_round_limit mode) f) /\
  forall f,whnf (S f) env [] (ctx G) (calls ns w (body t))=
    NeutralRun.result_at ns env [] (ctx G) (body t) d r normal_whnf_rounds f.
Proof.
  intros read valid plan' yes.
  pose proof (NeutralCost.exact read valid plan') as route.
  destruct (proj1 (@slice ns a env xs) read) as (_ & _ & see).
  pose proof (@NeutralRead.found ns a env xs w see valid) as src.
  pose proof (residual route src) as dst.
  pose proof (@argument w t n src yes) as ty.
  pose proof (trace route src ty) as path'.
  pose proof (PickEquation.equation path') as eq.
  destruct (@LinkedTrace.terminates _ tr E G state t (ex_intro _ _ ty)) as [sc _].
  assert (pg:ArrowMachine.program (ctx G) (body t))
    by (exists (length G),bottom,t;auto using PolicyPublic.bindings).
  split;[exact path'|]. split.
  - intro f. split.
    + rewrite (spine ns a),(@SpineType.checking _ tr E state _ G t a f dst),PickTyped.same.
      split;[tauto|intro le;exact (conj le (VIsDefEq_refl_r eq))].
    + rewrite !(spine ns a),(@SpineEqual.equality _ tr E state G _ t _ t f src dst),!PickTyped.same.
      split;[tauto|intro le;split;[exact le|now exists (A a)]].
  - split.
    + intros mode f. exact (@NeutralRun.method ns a env xs w d r mode [] _ _ f read valid plan' pg).
    + intro f. exact (@NeutralRun.public ns a env xs w d r [] _ _ f read valid plan' pg).
Qed.
End Fixed.

Print Assumptions glue.
Print Assumptions expand.
Print Assumptions residual.
Print Assumptions typed.
Print Assumptions trace.
Print Assumptions argument.
Print Assumptions checked.
