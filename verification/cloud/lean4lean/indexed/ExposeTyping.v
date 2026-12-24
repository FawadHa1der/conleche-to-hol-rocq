(** Reduction in the inference method is justified by the reflection
    of public whnf. Use conversion only after both sides have types. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader ReadSub ArrowMachine ArrowReader
  PrefixMatch PrefixMatchBridge PrefixMatchStream BodyCalc BodyTyping
  ConvertSweep ConvertGrade RunHeadReflect RunHeadGate Expose.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Derivation.
Context {ds:environment} {tr:list VDecl} {E:VEnv} {ps:list name}
  (formed:chunks ds) (state:certified ds tr E) (allow:name -> bool) (k b:nat).
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let cmp := meet b ds ps.
Let calc := derive allow k ds ps cmp.

Definition judgement (g:Syntax.context) G e ty :=
  exists x T, read ps (length (bound_context g)) e = Some x /\
    read ps (length (bound_context g)) ty = Some T /\ VHasType E (length ps) G x T.

Lemma reveal g G e ty :
  context ps (bound_context g) = Some G -> VCtxWF E (length ps) G ->
  (forall t, calc g e = Some t -> judgement g G e t) ->
  view allow k ds ps g (calc g e) = Some ty -> judgement g G e ty.
Proof.
  intros ctx valid ih h. destruct (view_method h) as (t & input & check & run & _).
  destruct (ih t input) as (X & T & x & raw & proof).
  assert (local : slots g (length (bound_context g))).
  { rewrite (context_size ctx). exact (context_slots ctx). }
  destruct (public_sound formed state local (gate_passive (ps:=ps) check) raw run)
    as (_ & Y & r & eq).
  destruct (VIsDefEq_isType wf valid proof) as [u sort].
  exists X,Y. exact (conj x (conj r (VDF_defeqDF (proj2 (eq G) _ valid sort) proof))).
Qed.

Theorem typed e : forall g G ty,
  context ps (bound_context g) = Some G -> VCtxWF E (length ps) G ->
  calc g e = Some ty -> judgement g G e ty.
Proof.
  unfold calc. induction e; intros g G ty ctx valid h; cbn [derive] in h;
    try solve [exact (ConvertGrade.typed formed state ctx valid h)].
  - destruct (view _ _ _ _ g _) as [[| | | | | | |n bi A B| | | |]|] eqn:f;
      try discriminate.
    destruct (derive _ _ _ _ _ g e2) as [t|] eqn:x; [|discriminate].
    destruct (cmp A t) eqn:match_type; [|discriminate]. injection h as <-.
    destruct (reveal ctx valid (fun t => IHe1 g G t ctx valid) f) as (F & U & p & q & op).
    destruct (IHe2 _ _ _ ctx valid x) as (X & T & r & s & arg).
    cbn [read] in q.
    destruct (read ps (length (bound_context g)) A) as [D|] eqn:a; [|discriminate].
    destruct (read ps (S (length (bound_context g))) B) as [C|] eqn:co; [|discriminate].
    injection q as <-.
    destruct (VIsDefEq_isType wf valid op) as [i sort].
    pose proof (proj1 (VHasType_forallE_inv wf sort)) as domain.
    pose proof (transport formed state valid a s domain arg match_type) as at_domain.
    exists (VApp F X),(vinst0 C X). split; [cbn [read]; now rewrite p,r|].
    split; [exact (read_instantiate co r)|exact (VHasType_app op at_domain)].
  - destruct (view _ _ _ _ g _) as [[]|] eqn:a;try discriminate.
    destruct (derive _ _ _ _ _ _ e2) as [t|] eqn:bh; [|discriminate]. injection h as <-.
    destruct (reveal ctx valid (fun t => IHe1 g G t ctx valid) a) as (A & U & p & q & dom).
    cbn [read] in q. destruct (vlevel_of_level ps l); [|discriminate]. injection q as <-.
    assert (gg : context ps (bound_context (push_binding g e1 None)) = Some (A::G))
      by (cbn [push_binding bound_context context]; now rewrite p,ctx).
    destruct (IHe2 _ _ _ gg (vctx_cons valid dom) bh) as (x & T & r & s & body).
    exists (VLam A x),(VForallE A T). cbn [push_binding bound_context read length] in *.
    rewrite p,r,s. repeat split. exact (VHasType_lam dom body).
  - destruct (view _ _ _ _ g _) as [[]|] eqn:a;try discriminate.
    destruct (view _ _ _ _ (push_binding _ _ _) _) as [[]|] eqn:bh;try discriminate.
    injection h as <-.
    destruct (reveal ctx valid (fun t => IHe1 g G t ctx valid) a) as (A & U & p & q & dom).
    cbn [read] in q. destruct (vlevel_of_level ps l) as [i|] eqn:left; [|discriminate].
    injection q as <-.
    assert (gg : context ps (bound_context (push_binding g e1 None)) = Some (A::G))
      by (cbn [push_binding bound_context context]; now rewrite p,ctx).
    pose proof (vctx_cons valid dom) as vg.
    destruct (reveal gg vg (fun t => IHe2 _ _ t gg vg) bh) as (B & V & r & s & cod).
    cbn [read] in s. destruct (vlevel_of_level ps l0) as [j|] eqn:right; [|discriminate].
    injection s as <-.
    exists (VForallE A B),(VSort (VLIMax i j)). cbn [push_binding bound_context length] in r.
    cbn [read vlevel_of_level]. rewrite p,r,left,right. repeat split.
    exact (VHasType_forallE dom cod).
Qed.

Theorem checked g G e ty :
  context ps (bound_context g) = Some G -> VCtxWF E (length ps) G ->
  (exists t, calc g e = Some t) ->
  infer (S k) ds ps g e = Accept ty -> judgement g G e ty.
Proof.
  intros ctx valid [t h] run. rewrite (Expose.agrees h run). exact (typed ctx valid h).
Qed.
End Derivation.

Print Assumptions reveal.
Print Assumptions typed.
Print Assumptions checked.
