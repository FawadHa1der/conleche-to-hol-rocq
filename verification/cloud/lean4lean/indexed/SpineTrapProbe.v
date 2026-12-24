(** Pointwise observations of all words and all pairs of words.
    The two tables agree even when the probes use different identity
    seeds and the same declaration is looked up many times. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy
  Primitives SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf PrefixMatchAlias
  BottomCompare BottomSelfRaw PrefixMatchBridge MotiveDeclHistory.
From Joint Require BottomAdmit BottomEntry BottomHistory BottomSelfBill BottomSelfPublic
  BottomRepair BottomCheck BottomDecision CrossBase ReferenceInfer ReferenceWhnf SpineInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import SpineTrap SpineTrapWords.
From Joint Require BottomRaw BottomRawInfer CallEqualRaw.

Lemma local env c d g f :
  defeq f env [] g (body (ident c)) (body (ident d)) =
  match f with
  | 0 => Decline OutOfFuel
  | S n => if core_alpha_eq (body (ident c)) (body (ident d)) then Accept true
    else if bill c d <=? n then Accept (same c d) else Decline OutOfFuel
  end.
Proof.
  destruct f as [|f];[reflexivity|].
  unfold defeq. rewrite !BottomSelf.support. cbn [andb].
  rewrite !CrossBase.head_step_eq,!BottomSelf.form.
  unfold defeq_step,core_quick. cbv zeta. destruct (core_alpha_eq _ _);[reflexivity|].
  change (defeq_method (inference_only ?k)) with (defeq_method k).
  rewrite !BottomRaw.conversion.
  destruct (Nat.leb_spec (bill c d) f);[|reflexivity].
  pose proof (BottomSelfBill.positive c d). destruct f;[lia|]. destruct (same c d);reflexivity.
Qed.

Definition codomain b (w:list op) c := match w with []=>D c | _::_=>D b end.
Definition takes b good i := match i with M=>domain b good | _=>D b end.

Section Words.
Variables (b:Arrows.tree) (good:bool) (g:context).
Let env:=table b good.

Lemma hit i :
  find_decl (symbol i) env =
    Some (entry mode (symbol i) [] (paint (arr (takes b good i) (D b))) (body (fn b good i))).
Proof. destruct i;reflexivity. Qed.

Lemma known w c :
  CallEqualRaw.known env g (word w c) (codomain b w c).
Proof.
  destruct w as [|i w].
  - split;[apply supported|]. split;[reflexivity|]. split.
    + left. exact (unchecked_ident env g c 1).
    + intro n. exact (unchecked_ident env g c (S (S n))).
  - exact (@CallEqualRaw.call env (symbol i) mode (takes b good i) (D b) _ g _
      (hit i) (supported env w c)).
Qed.

Lemma unchecked w c f :
  read env g f (word w c) =
    if (match w with []=>1 | _::_=>2 end)<=?f then Accept (paint (codomain b w c))
    else Decline OutOfFuel.
Proof.
  destruct w as [|i w];[apply unchecked_ident|].
  destruct f as [|[|n]];[reflexivity|destruct i;reflexivity|].
  exact (proj2 (proj2 (proj2 (known (i::w) c))) n).
Qed.

Lemma conversion w u c d f :
  w<>[] \/ u<>[] ->
  defeq f env [] g (word w c) (word u d)=
    CallEqualRaw.answer f (word w c) (word u d) (codomain b w c) (codomain b u d).
Proof.
  intro app. apply CallEqualRaw.raw;[apply known|apply known|].
  intros rec n miss. unfold core_quick. rewrite miss.
  destruct w,u;try reflexivity. tauto.
Qed.
End Words.

Definition equivalent (p q:environment) :=
  forall w c g f,
    whnf f p [] g (word w c)=whnf f q [] g (word w c) /\
    read p g f (word w c)=read q g f (word w c) /\
    forall u d,
      defeq f p [] g (word w c) (word u d)=defeq f q [] g (word w c) (word u d).

Theorem profiles b : equivalent (table b true) (table b false).
Proof.
  intros w c g f. split;[now rewrite !whnf_word|].
  split;[now rewrite !unchecked|]. intros u d.
  destruct w,u;[cbn [word];now rewrite !local|..];now rewrite !conversion by (first [left;discriminate|right;discriminate]).
Qed.

Print Assumptions local.
Print Assumptions hit.
Print Assumptions known.
Print Assumptions unchecked.
Print Assumptions conversion.
Print Assumptions profiles.
