(** An arbitrary supported local program can occur under all three
    named operations. Charge the first delta round separately from
    subsequent beta and delta steps on the reset depth budget. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy
  Primitives SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomWorld BottomView BottomSelf PrefixMatchAlias SpineTrap SpineTrapWords.
From Joint Require BottomRawInfer ReferenceWhnfProgram Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint wrap (w:list op) (x:expr) :=
  match w with
  | []=>x
  | i::u=>EApp (EConst (symbol i) []) (wrap u x)
  end.
Fixpoint live (w:list op) :=
  match w with []=>true | I::u=>live u | _::_=>false end.

Lemma supported env w x : core_supported env x=true -> core_supported env (wrap w x)=true.
Proof. induction w;[auto|]. intro h. exact (IHw h). Qed.

Section Flow.
Variables (b:Arrows.tree) (good:bool) (ps:list name) (g:context) (x:expr).
Let env:=table b good.
Let go f:=step b good ps g f.
Definition pending i w := EApp (body (fn b good i)) (wrap w x).

Hypothesis pg : program g x.

Lemma open_call i w f :
  go (S f) (wrap (i::w) x) = Accept (WhnfContinue (pending i w)).
Proof. unfold pending. destruct pg as (k & p & t & _ & _ & ->). destruct i,w,t;reflexivity. Qed.

Lemma forward_call i w f :
  go (S (S f)) (pending I (i::w)) = Accept (WhnfContinue (pending i w)).
Proof. unfold pending. destruct pg as (k & p & t & _ & _ & ->). destruct i,w,t;reflexivity. Qed.

Lemma discard a w f :
  go (S f) (EApp (body (funK a b)) (wrap w x))=Accept (WhnfDone (body (ident b))).
Proof.
  change (Accept (WhnfDone (instantiate_many (body (ident b)) [wrap w x])) =
    Accept (WhnfDone (body (ident b)))).
  rewrite instantiate_many_single,BottomSelf.form. unfold instantiate. cbn [Syntax.subst].
  now rewrite BottomView.subst.
Qed.
Definition deliver w f :=
  if live w then core f env ps g x else Accept (body (ident b)).

Lemma loop i w m f :
  run_whnf_rounds m (go (S (S f))) (pending i w) =
  if length_used (i::w)<=?m then deliver (i::w) (S (S f))
  else Decline OutOfFuel.
Proof.
  revert m i. induction w as [|j w ih];intros [|m] [| |];try reflexivity.
  all: try (cbn [run_whnf_rounds];unfold pending;cbn [fn];rewrite discard;reflexivity).
  - exact (@ReferenceWhnfProgram.beta env ps g (D b) x (S f) m pg).
  - cbn [run_whnf_rounds]. rewrite forward_call. exact (ih m j).
Qed.

Definition allowed w f m :=
  (Nat.min 2 (length_used w)<=?f) && (S (length_used w)<=?m).

Lemma rounds i w m f :
  run_whnf_rounds m (go f) (wrap (i::w) x) =
  if allowed (i::w) f m then deliver (i::w) f else Decline OutOfFuel.
Proof.
  unfold allowed. destruct f as [|f].
  { destruct m,i;reflexivity. }
  destruct m as [|m];[now rewrite andb_false_r|].
  cbn [run_whnf_rounds]. rewrite open_call. cbn [Syntax.bind].
  destruct f as [|f].
  - destruct i,w as [|j w],m;try reflexivity;
      try (cbn [run_whnf_rounds];unfold pending;cbn [fn];rewrite discard;reflexivity).
    all: try exact (@ReferenceWhnfProgram.beta env ps g (D b) x 0 m pg).
    all: try (destruct j;reflexivity).
  - rewrite loop. destruct i,w as [|[| |] w];reflexivity.
Qed.

Theorem public i w f : core_supported env x=true ->
  whnf (S f) env ps g (wrap (i::w) x) =
  if allowed (i::w) f normal_whnf_rounds
  then if live (i::w) then whnf f env ps g x else Accept (body (ident b))
  else Decline OutOfFuel.
Proof.
  intro ok. rewrite (public_core ps f pg ok). unfold whnf. rewrite supported by assumption.
  exact (rounds i w normal_whnf_rounds f).
Qed.
End Flow.

Print Assumptions supported.
Print Assumptions loop.
Print Assumptions rounds.
Print Assumptions public.

Print Assumptions open_call.
Print Assumptions forward_call.
Print Assumptions discard.
