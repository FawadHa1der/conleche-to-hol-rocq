(** Integrate the semantic conversion test at every application of the
    existing structural type synthesis, including open subexpressions. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader ReadSub ReadSubAlpha PrefixMatch
  PrefixMatchInst PrefixMatchBridge PrefixMatchStream BodyCalc BodyTyping ConvertSweep.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Derivation.
Context {ds:environment} {tr:list VDecl} {E:VEnv} {ps:list name}
  (formed:chunks ds) (state:certified ds tr E) (k:nat).
Let cmp := meet k ds ps.
Let wf := VEnvDeclsWF_to_VEnvWF (history state).
Let rel := proj1 (proj2 (recover state)).

Theorem typed e : forall bs G ty,
  context ps bs = Some G -> VCtxWF E (length ps) G -> grade cmp ds ps bs e = Some ty ->
  exists x T, read ps (length bs) e = Some x /\ read ps (length bs) ty = Some T /\
    VHasType E (length ps) G x T.
Proof.
  induction e; intros bs G ty g valid h; cbn [grade] in h; try discriminate.
  - destruct (nth_error bs n) as [b|] eqn:f; [|discriminate]. injection h as <-.
    destruct (read_lookup g f) as [A [d [r [l v]]]].
    exists (VBVar n), (vliftN (S n) 0 A). split.
    + cbn [read]. now rewrite (proj2 (Nat.ltb_lt n (length bs)) ltac:(lia)).
    + split; [rewrite l;apply read_lift;exact r|apply VHasType_bvar;exact v].
  - destruct (check_level ps l) as [[]| |] eqn:check; try discriminate. injection h as <-.
    destruct (@check_level_sound_vlevel ps l check) as [u [r ok]].
    exists (VSort u),(VSort (VLSucc u)). cbn [read vlevel_of_level].
    rewrite r. repeat split. now apply VHasType_sort.
  - destruct (get_constant ds ps n l) as [d| |] eqn:f; try discriminate. injection h as <-.
    assert (ok : infer 1 ds ps empty_context (EConst n l) =
        Accept (instantiate_levels (decl_params d) l (decl_type d))).
    { apply infer_iff. split; [lia|now exists d]. }
    destruct (infer_constant rel ok) as [x [T [p [q t]]]].
    exists x,T. split; [exact p|]. split; [eapply deepen;[apply Nat.le_0_l|exact q]|apply t].
  - destruct (grade cmp ds ps bs e1) as [[| | | | | | |n bi A B| | | |]|] eqn:f;
      try discriminate.
    destruct (grade cmp ds ps bs e2) as [t|] eqn:x; [|discriminate].
    destruct (cmp A t) eqn:match_type; [|discriminate]. injection h as <-.
    destruct (IHe1 _ _ _ g valid f) as [F [U [p [q op]]]].
    destruct (IHe2 _ _ _ g valid x) as [X [T [r [s arg]]]].
    cbn [read] in q. destruct (read ps (length bs) A) as [D|] eqn:a; [|discriminate].
    destruct (read ps (S (length bs)) B) as [C|] eqn:b; [|discriminate].
    injection q as <-.
    destruct (VIsDefEq_isType wf valid op) as [i sort].
    pose proof (proj1 (VHasType_forallE_inv wf sort)) as domain.
    pose proof (transport formed state valid a s domain arg match_type) as at_domain.
    exists (VApp F X),(vinst0 C X). split; [cbn [read]; now rewrite p,r|].
    split; [exact (read_instantiate b r)|exact (VHasType_app op at_domain)].
  - destruct (exposed ps (grade cmp ds ps bs e1)) as [u|] eqn:a;
      [|discriminate]. apply exposed_ok in a as [a _].
    destruct (grade cmp ds ps (Build_binding e1 None :: bs) e2)
      as [t|] eqn:b'; [|discriminate]. injection h as <-.
    destruct (IHe1 _ _ _ g valid a) as [A [U [p [q dom]]]].
    cbn [read] in q. destruct (vlevel_of_level ps u); [|discriminate]. injection q as <-.
    assert (gg : context ps (Build_binding e1 None :: bs) = Some (A::G))
      by (cbn [context]; now rewrite p,g).
    destruct (IHe2 _ _ _ gg (vctx_cons valid dom) b') as [x [T [r [s body]]]].
    exists (VLam A x),(VForallE A T). cbn [read length] in *.
    rewrite p,r,s. repeat split. exact (VHasType_lam dom body).
  - destruct (exposed ps (grade cmp ds ps bs e1)) as [u|] eqn:a;
      [|discriminate]. apply exposed_ok in a as [a _].
    destruct (exposed ps (grade cmp ds ps (Build_binding e1 None :: bs) e2))
      as [v|] eqn:b'; [|discriminate]. apply exposed_ok in b' as [b' _].
    injection h as <-. destruct (IHe1 _ _ _ g valid a) as [A [U [p [q dom]]]].
    cbn [read] in q. destruct (vlevel_of_level ps u) as [i|] eqn:l; [|discriminate].
    injection q as <-.
    assert (gg : context ps (Build_binding e1 None :: bs) = Some (A::G))
      by (cbn [context]; now rewrite p,g).
    destruct (IHe2 _ _ _ gg (vctx_cons valid dom) b') as [B [V [r [s cod]]]].
    cbn [read] in s. destruct (vlevel_of_level ps v) as [j|] eqn:m; [|discriminate].
    injection s as <-.
    exists (VForallE A B),(VSort (VLIMax i j)). cbn [length] in r.
    cbn [read vlevel_of_level]. rewrite p,r,l,m. repeat split.
    exact (VHasType_forallE dom cod).
Qed.

Theorem infer_typed e g G ty fuel :
  context ps (bound_context g) = Some G -> VCtxWF E (length ps) G ->
  (exists z, grade cmp ds ps (bound_context g) e = Some z) ->
  infer fuel ds ps g e = Accept ty ->
  exists x T, read ps (length (bound_context g)) e = Some x /\
    read ps (length (bound_context g)) ty = Some T /\ VHasType E (length ps) G x T.
Proof.
  intros ctx valid [z shape] ok. rewrite (agrees shape ok). exact (typed ctx valid shape).
Qed.
End Derivation.

(** A successful derivation is stable when more comparisons succeed. *)
Theorem extend_grade (p q:expr -> expr -> bool) ds ps e :
  (forall x y, p x y = true -> q x y = true) -> forall bs t,
  grade p ds ps bs e = Some t -> grade q ds ps bs e = Some t.
Proof.
  intro ext. induction e; intros bs t h; cbn [grade] in *; try exact h.
  - destruct (grade p ds ps bs e1) as [u|] eqn:a; [|discriminate].
    rewrite (IHe1 _ _ a).
    destruct (grade p ds ps bs e2) as [v|] eqn:b; [|destruct u;discriminate].
    rewrite (IHe2 _ _ b). destruct u;try discriminate.
    destruct (p u1 v) eqn:m;[now rewrite (ext _ _ m)|discriminate].
  - destruct (exposed ps (grade p ds ps bs e1)) as [i|] eqn:a; [|discriminate].
    destruct (exposed_ok a) as [g _]. rewrite (IHe1 _ _ g). rewrite g in a. rewrite a.
    destruct (grade p ds ps (Build_binding e1 None :: bs) e2) eqn:z;[|discriminate].
    now rewrite (IHe2 _ _ z).
  - destruct (exposed ps (grade p ds ps bs e1)) as [i|] eqn:a; [|discriminate].
    destruct (exposed ps (grade p ds ps (Build_binding e1 None :: bs) e2))
      as [j|] eqn:z; [|discriminate].
    destruct (exposed_ok a) as [g _]. destruct (exposed_ok z) as [u _].
    rewrite (IHe1 _ _ g),(IHe2 _ _ u). rewrite g in a. rewrite u in z. now rewrite a,z.
Qed.

Lemma lift_syntax ds ps e bs t k : grade expr_eqb ds ps bs e = Some t ->
  grade (meet k ds ps) ds ps bs e = Some t.
Proof. apply extend_grade. intros; now apply direct. Qed.

Lemma lift_budget ds ps e bs t k j : k <= j ->
  grade (meet k ds ps) ds ps bs e = Some t ->
  grade (meet j ds ps) ds ps bs e = Some t.
Proof. intro h. apply extend_grade. intros; now apply (more h). Qed.

Print Assumptions typed.
Print Assumptions infer_typed.
Print Assumptions extend_grade.
Print Assumptions lift_syntax.
Print Assumptions lift_budget.
