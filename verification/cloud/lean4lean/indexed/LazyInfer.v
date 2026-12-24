(** Factor the operational route out of positive inference. It need
    only imply an actual successful comparison. Derivability still
    uses a separate semantic sweep. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import Syntax Checker EagerPolicy SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Generated CrossBase CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream BodyCalc BodyTyping
  ConvertSweep RunHeadReflect RunHeadGate Expose ExposeTyping
  AutoGate AutoInfer PositiveCompare PositiveInfer LazyCompare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition test := reduction_mode -> nat -> environment -> list name ->
  Syntax.context -> expr -> expr -> bool.
Definition reliable (r:test) := forall mode n ds ps g t s,
  r mode n ds ps g t s = true ->
  defeq_method (checker_mode mode n ds ps) g t s = Accept true.
Definition includes (r q:test) := forall mode n ds ps g t s,
  r mode n ds ps g t s = true -> q mode n ds ps g t s = true.

Lemma lazy_reliable : reliable LazyCompare.route.
Proof. exact LazyCompare.route_ok. Qed.

Section Synthesis.
Variable choose : test.
Hypothesis works : reliable choose.
Definition argument k ds ps g x :=
  choose (if is_eager_reduce_argument x then EagerReduction else NormalReduction) k ds ps g.

Lemma application_ok k ds ps g x A B : argument k ds ps g x A B = true ->
  application_type_defeq (checker k ds ps) g x A B = Accept true.
Proof.
  unfold argument, application_type_defeq.
  destruct (is_eager_reduce_argument x);destruct k;apply works.
Qed.

Context (budget k:nat) (ds:environment) (ps:list name).
Let see := view (maximal ds) (S k) ds ps.
Let cmp := meet budget ds ps.

Fixpoint calc (g:Syntax.context) (e:expr) : option expr :=
  match e with
  | EApp f x =>
      match see g (calc g f), calc g x with
      | Some (EPi _ _ A B), Some T =>
          if cmp A T && argument (S k) ds ps g x A T
          then Some (instantiate B x) else None
      | _, _ => None
      end
  | ELam n bi A b =>
      match see g (calc g A) with
      | Some (ESort _) => option_map (EPi n bi A) (calc (push_binding g A None) b)
      | _ => None
      end
  | EPi _ _ A B =>
      let h := push_binding g A None in
      match see g (calc g A), see h (calc h B) with
      | Some (ESort u), Some (ESort v) => Some (ESort (LIMax u v))
      | _, _ => None
      end
  | _ => grade core_alpha_eq ds ps (bound_context g) e
  end.

Lemma to_derive e : forall g ty,
  calc g e = Some ty -> derive (maximal ds) (S k) ds ps cmp g e = Some ty.
Proof.
  induction e;intros g ty h;cbn [calc derive] in *;try exact h.
  - destruct (see g _) as [[| | | | | | |n bi A B| | | |]|] eqn:f;try discriminate.
    destruct (calc g e2) as [t|] eqn:x;[|discriminate].
    destruct (cmp A t && _) eqn:c;[|discriminate]. apply andb_true_iff in c as [p _].
    destruct (view_method f) as (u & r & _). unfold see in f.
    now rewrite (IHe1 _ _ r),<-r,f,(IHe2 _ _ x),p.
  - destruct (see g _) as [[]|] eqn:a;try discriminate.
    destruct (calc _ e2) as [t|] eqn:bh; [|discriminate].
    destruct (view_method a) as (u & r & _). unfold see in a.
    now rewrite (IHe1 _ _ r),<-r,a,(IHe2 _ _ bh).
  - destruct (see g _) as [[]|] eqn:a;try discriminate.
    destruct (see (push_binding _ _ _) _) as [[]|] eqn:bh;try discriminate.
    destruct (view_method a) as (u & r & _).
    destruct (view_method bh) as (v & s & _). unfold see in a,bh.
    now rewrite (IHe1 _ _ r),<-r,a,(IHe2 _ _ s),<-s,bh.
Qed.

Theorem fast e : forall g ty,
  calc g e = Some ty -> infer (S (S k)) ds ps g e = Accept ty.
Proof.
  induction e;intros g ty h;cbn [calc] in h;
    try solve [exact (BodyCalc.fast k h)];
    rewrite infer_step_eq;
    try (setoid_rewrite infer_step_eq in IHe1; setoid_rewrite infer_step_eq in IHe2);
    cbn [infer_step].
  - destruct (see g _) as [[| | | | | | |n bi A B| | | |]|] eqn:f;try discriminate.
    destruct (calc g e2) as [t|] eqn:x; [|discriminate].
    destruct (cmp A t && _) eqn:c;[|discriminate]. injection h as <-.
    apply andb_true_iff in c as [_ p].
    destruct (view_method f) as (u & r & _ & _ & w).
    rewrite (IHe1 _ _ r). cbn [Syntax.bind]. rewrite w,(IHe2 _ _ x). cbn [Syntax.bind].
    rewrite (application_ok p). reflexivity.
  - destruct (see g _) as [[]|] eqn:a;try discriminate.
    destruct (calc _ e2) as [t|] eqn:bh; [|discriminate]. injection h as <-.
    destruct (view_method a) as (u & r & _ & _ & p).
    rewrite (IHe1 _ _ r). cbn [Syntax.bind]. rewrite p,(IHe2 _ _ bh). reflexivity.
  - destruct (see g _) as [[]|] eqn:a;try discriminate.
    destruct (see (push_binding _ _ _) _) as [[]|] eqn:bh;try discriminate.
    injection h as <-.
    destruct (view_method a) as (u & r & _ & _ & p).
    destruct (view_method bh) as (v & s & _ & _ & q).
    rewrite (IHe1 _ _ r). cbn [Syntax.bind]. rewrite p,(IHe2 _ _ s). cbn [Syntax.bind].
    now rewrite q.
Qed.

Theorem typed tr E g G e t :
  chunks ds -> certified ds tr E -> context ps (bound_context g) = Some G ->
  VCtxWF E (length ps) G -> calc g e = Some t ->
  infer (S (S k)) ds ps g e = Accept t /\ judgement (ps:=ps) (E:=E) g G e t.
Proof.
  intros formed state ctx wf h. split;[exact (fast h)|].
  exact (ExposeTyping.typed formed state ctx wf (to_derive h)).
Qed.
End Synthesis.

Lemma monotone r q : includes r q -> forall b k ds ps e g t,
  calc r b k ds ps g e = Some t -> calc q b k ds ps g e = Some t.
Proof.
  intros larger b k ds ps e. induction e;intros g t h;cbn [calc] in *;try exact h.
  - destruct (view _ _ _ _ g _) as [[| | | | | | |n bi A B| | | |]|] eqn:f;try discriminate.
    destruct (calc r _ _ _ _ _ e2) as [v|] eqn:x;[|discriminate].
    destruct (meet _ _ _ _ _ && _) eqn:c;[|discriminate]. apply andb_true_iff in c as [p z].
    destruct (view_method f) as (u & w & _).
    rewrite (IHe1 _ _ w),<-w,f,(IHe2 _ _ x),p.
    unfold argument in *. now rewrite (larger _ _ _ _ _ _ _ z).
  - destruct (view _ _ _ _ g _) as [[]|] eqn:a;try discriminate.
    destruct (calc r _ _ _ _ _ e2) as [v|] eqn:x; [|discriminate].
    destruct (view_method a) as (u & w & _).
    now rewrite (IHe1 _ _ w),<-w,a,(IHe2 _ _ x).
  - destruct (view _ _ _ _ g _) as [[]|] eqn:a;try discriminate.
    destruct (view _ _ _ _ (push_binding _ _ _) _) as [[]|] eqn:bh;try discriminate.
    destruct (view_method a) as (u & w & _).
    destruct (view_method bh) as (v & z & _).
    now rewrite (IHe1 _ _ w),<-w,a,(IHe2 _ _ z),<-z,bh.
Qed.

Theorem improves b k ds ps e g t :
  PositiveInfer.calc b k ds ps g e = Some t ->
  calc LazyCompare.route b k ds ps g e = Some t.
Proof.
  exact (@monotone PositiveCompare.route LazyCompare.route LazyCompare.extends b k ds ps e g t).
Qed.

Print Assumptions lazy_reliable.
Print Assumptions application_ok.
Print Assumptions to_derive.
Print Assumptions fast.
Print Assumptions typed.
Print Assumptions monotone.
Print Assumptions improves.
