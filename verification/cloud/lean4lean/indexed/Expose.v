(** A type may compute to a sort or a dependent product. Consult
    public whnf at the depth used by the recursive inference method.
    Check passivity on computed types, not on the term itself. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Generated CrossBase CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream BodyCalc BodyTyping
  RunHeadReflect RunHeadGate ConvertSweep.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Algorithm.
Context (allow:name -> bool) (k:nat) (ds:environment) (ps:list name).
Definition view (g:Syntax.context) (raw:option expr) :=
  match raw with
  | Some t =>
      if gate allow ds t then
        match whnf k ds ps g t with Accept a => Some a | _ => None end
      else None
  | None => None
  end.

Lemma view_method g raw a : view g raw = Some a ->
  exists t, raw = Some t /\ gate allow ds t = true /\
    whnf k ds ps g t = Accept a /\ whnf_method (checker k ds ps) g t = Accept a.
Proof.
  unfold view. destruct raw as [t|]; [|discriminate].
  destruct (gate allow ds t) eqn:p;[|discriminate].
  destruct (whnf k ds ps g t) eqn:h;try discriminate. injection 1 as <-.
  exists t. repeat split; try assumption.
  destruct k; [discriminate|]. unfold whnf in h.
  destruct (core_supported ds t); [exact h|discriminate].
Qed.

Variable cmp : expr -> expr -> bool.

Fixpoint derive (g:Syntax.context) (e:expr) : option expr :=
  match e with
  | EApp f x =>
      match view g (derive g f), derive g x with
      | Some (EPi _ _ A B), Some T => if cmp A T then Some (instantiate B x) else None
      | _, _ => None
      end
  | ELam n bi A b =>
      match view g (derive g A) with
      | Some (ESort _) => option_map (EPi n bi A) (derive (push_binding g A None) b)
      | _ => None
      end
  | EPi _ _ A B =>
      let h := push_binding g A None in
      match view g (derive g A), view h (derive h B) with
      | Some (ESort u), Some (ESort v) => Some (ESort (LIMax u v))
      | _, _ => None
      end
  | _ => grade cmp ds ps (bound_context g) e
  end.

Theorem agrees e : forall g ty z,
  derive g e = Some ty -> infer (S k) ds ps g e = Accept z -> z = ty.
Proof.
  induction e;intros g ty z h ok;cbn [derive] in h;
    try solve [exact (BodyCalc.agrees h ok)];
    rewrite infer_step_eq in ok;cbn [infer_step] in ok.
  - destruct (view g (derive g e1)) as [[| | | | | | |n bi A B| | | |]|] eqn:f;
      try discriminate.
    destruct (derive g e2) as [t|] eqn:x; [|discriminate].
    destruct (cmp A t);[|discriminate]. injection h as <-.
    destruct (view_method f) as (u & r & _ & _ & p).
    apply accepted_bind in ok as [T [op ok]]. rewrite (IHe1 _ _ _ r op),p in ok.
    cbn [Syntax.bind] in ok. apply accepted_bind in ok as [_ [_ ok]]. now injection ok.
  - destruct (view g (derive g e1)) as [[]|] eqn:a; try discriminate.
    destruct (derive (push_binding g e1 None) e2) as [t|] eqn:bh; [|discriminate].
    injection h as <-. apply accepted_bind in ok as [_ [_ ok]].
    apply accepted_bind in ok as [r [body ok]]. injection ok as <-.
    now rewrite (IHe2 _ _ _ bh body).
  - destruct (view g (derive g e1)) as [[]|] eqn:a; try discriminate.
    destruct (view (push_binding g e1 None) (derive (push_binding g e1 None) e2))
      as [[]|] eqn:bh;try discriminate. injection h as <-.
    destruct (view_method a) as (u & r & _ & _ & p).
    destruct (view_method bh) as (v & s & _ & _ & q).
    apply accepted_bind in ok as [T [dom ok]]. rewrite (IHe1 _ _ _ r dom),p in ok.
    cbn [Syntax.bind] in ok. apply accepted_bind in ok as [U [cod ok]].
    rewrite (IHe2 _ _ _ s cod),q in ok. now injection ok.
Qed.
End Algorithm.

(** Successful syntax comparison gives actual public inference,
    even with hidden products and sorts. *)
Theorem fast allow k ds ps e : forall g ty,
  derive allow (S k) ds ps core_alpha_eq g e = Some ty ->
  infer (S (S k)) ds ps g e = Accept ty.
Proof.
  induction e;intros g ty h;cbn [derive] in h;
    try solve [exact (BodyCalc.fast k h)];
    rewrite infer_step_eq;
    try (setoid_rewrite infer_step_eq in IHe1; setoid_rewrite infer_step_eq in IHe2);
    cbn [infer_step].
  - destruct (view _ _ _ _ g _) as [[| | | | | | |n bi A B| | | |]|] eqn:f;
      try discriminate.
    destruct (derive _ _ _ _ _ g e2) as [t|] eqn:x; [|discriminate].
    destruct (core_alpha_eq A t) eqn:c;[|discriminate]. injection h as <-.
    destruct (view_method f) as (u & r & _ & _ & p).
    rewrite (IHe1 _ _ r). cbn [Syntax.bind]. rewrite p,(IHe2 _ _ x). cbn [Syntax.bind].
    rewrite (compare_fast k ds ps g e2 c). reflexivity.
  - destruct (view _ _ _ _ g _) as [[]|] eqn:a;try discriminate.
    destruct (derive _ _ _ _ _ _ e2) as [t|] eqn:bh; [|discriminate]. injection h as <-.
    destruct (view_method a) as (u & r & _ & _ & p).
    rewrite (IHe1 _ _ r). cbn [Syntax.bind]. rewrite p,(IHe2 _ _ bh). reflexivity.
  - destruct (view _ _ _ _ g _) as [[]|] eqn:a;try discriminate.
    destruct (view _ _ _ _ (push_binding _ _ _) _) as [[]|] eqn:bh;try discriminate.
    injection h as <-.
    destruct (view_method a) as (u & r & _ & _ & p).
    destruct (view_method bh) as (v & s & _ & _ & q).
    rewrite (IHe1 _ _ r). cbn [Syntax.bind]. rewrite p,(IHe2 _ _ s). cbn [Syntax.bind].
    now rewrite q.
Qed.

Print Assumptions view_method.
Print Assumptions agrees.
Print Assumptions fast.
