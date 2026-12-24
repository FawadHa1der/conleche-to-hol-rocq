(** Only successful delta steps count against the round cap before
    the final round. One open identity outside a hidden head consumes
    two depth units even though just one delta step occurs. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require PolicyHead PolicyCore.
From Joint Require Import SpineInfer.

From Joint Require PolicyLocal.
Local Abbreviation go := PolicyLocal.step.

From Joint Require Import PolicyLink.

Inductive exit :=
  | input
  | restart (t:tm Arrows.tree)
  | stuck (w:list frame).

Fixpoint target w :=
  match w with
  | []=>input
  | a::u=>if opens a then
      match replacement a with Some t=>restart t | None=>target u end
    else stuck (a::u)
  end.

Fixpoint used w :=
  match w with
  | []=>0
  | a::u=>if opens a then
      match replacement a with Some _=>1 | None=>S (used u) end
    else 0
  end.

Definition need a (w:list frame) :=
  if opens a then
    match replacement a,w with None,_::_=>2 | _,_=>1 end
  else 1.

Section Reduction.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:Syntax.context) (x:expr).
Hypothesis pg : program g x.
Definition answer f z :=
  match z with
  | input=>core f env ps g x
  | restart t=>core f env ps g (body t)
  | stuck w=>Accept (wrap w x)
  end.

Definition continuation a w :=
  match replacement a with None=>used w | Some _=>0 end.
Definition outcome a w :=
  match replacement a with None=>target w | Some t=>restart t end.

Lemma pending a w m f : ready a -> Forall (known env) w ->
  run_whnf_rounds m (go mode env ps g (S (S f))) (red a w x)=
  if continuation a w <? m then answer (S (S f)) (outcome a w)
  else Decline OutOfFuel.
Proof.
  revert a m. induction w as [|j w ih];intros a [|m] ok valid;try reflexivity;
    unfold red,code,continuation,outcome,ready in *;destruct (replacement a) as [t|].
  - exact (@PolicyLocal.ignore mode env ps g (S f) m (dom (sig a)) t x ok).
  - exact (@PolicyLocal.beta mode env ps g (S f) m (dom (sig a)) x pg).
  - exact (@PolicyLocal.ignore mode env ps g (S f) m (dom (sig a)) t (wrap (j::w) x) ok).
  - inversion valid as [|? ? first_ok tail];subst.
    cbn [run_whnf_rounds]. rewrite pass by assumption.
    unfold next. cbn [Syntax.bind used target]. destruct (opens j);[|reflexivity].
    specialize (ih j m (proj2 first_ok) tail). unfold red,code.
    destruct (replacement j);exact ih.
Qed.

Theorem rounds a w m f : Forall (known env) (a::w) ->
  run_whnf_rounds m (go mode env ps g f) (wrap (a::w) x)=
  if (need a w<=?f) && (used (a::w)<?m)
  then answer f (target (a::w)) else Decline OutOfFuel.
Proof.
  intro valid. inversion valid as [|? ? hit tail];subst.
  destruct m as [|m];[now rewrite andb_false_r|].
  destruct f as [|f].
  - unfold need. destruct (opens a), (replacement a), w;reflexivity.
  - cbn [run_whnf_rounds]. rewrite first by assumption.
    unfold next,need. cbn [Syntax.bind target used]. destruct (opens a);[|reflexivity].
    destruct f as [|f].
    + pose proof (proj2 hit) as ok. unfold ready in ok. unfold red,code.
      destruct (replacement a) as [t|];[destruct m as [|m]|destruct w as [|j w],m as [|m]];
        try reflexivity.
      * exact (@PolicyLocal.ignore mode env ps g 0 m (dom (sig a)) t (wrap w x) ok).
      * exact (@PolicyLocal.beta mode env ps g 0 m (dom (sig a)) x pg).
    + rewrite pending by (try apply (proj2 hit);assumption).
      unfold continuation,outcome. destruct (replacement a),w;reflexivity.
Qed.

Theorem method a w f : Forall (known env) (a::w) ->
  whnf_method (checker_mode mode (S f) env ps) g (wrap (a::w) x)=
  if (need a w<=?f) && (used (a::w)<?whnf_round_limit mode)
  then answer f (target (a::w)) else Decline OutOfFuel.
Proof. intro ok. exact (@rounds a w (whnf_round_limit mode) f ok). Qed.

End Reduction.

Theorem public env ps g x a w f : program g x -> core_supported env x=true ->
  Forall (known env) (a::w) ->
  whnf (S f) env ps g (wrap (a::w) x)=
  if (need a w<=?f) && (used (a::w)<?normal_whnf_rounds)
  then answer env ps g x f (target (a::w)) else Decline OutOfFuel.
Proof.
  intros pg ok valid. unfold whnf. rewrite supported by assumption.
  exact (@method NormalReduction env ps g x pg a w f valid).
Qed.

Print Assumptions pending.
Print Assumptions rounds.
Print Assumptions method.
Print Assumptions public.
