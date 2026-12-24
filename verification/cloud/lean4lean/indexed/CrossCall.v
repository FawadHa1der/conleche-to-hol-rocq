(** Checking the five-argument application, the sole remaining test is the comparison between B at the written selector and B at the actual index. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive SemanticModel
  UniverseSoundness DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank CallReader LimitDecl LimitTelescope LimitDependent
  LimitRaised LimitProject FibreGate LimitGate DualOpen DualReader DualChecks.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import CrossBase.
Definition fibre v i := EApp (EConst nameB [v]) (selector v (arm i)).
Definition run_cmp {A:Type} (out:A) (r:result bool) :=
  ignored <- (ok <- r ;; require ok TypeMismatch) ;; Accept out.
Definition test_family tail ps n v b i :=
  defeq_method (checker n (block ++ tail) ps) (here v) (fibre v i) (fibre v b).
Lemma call_step tail ps n v b i :
    check_level ps v = Accept tt -> level_eqb v v = true ->
    call tail ps (S (S n)) v b i =
    run_cmp (output v b i) (test_family tail ps (S n) v b i).
Proof.
intros h e. destruct b,i; unfold call; rewrite infer_step_eq.
all: (
cbv [program plug lhs index arm selector DualOpen.ctor subst_levels subst_level lookup_level
  u map infer_step];
rewrite name_eqb_refl; cbn [Syntax.bind];
rewrite (lookup_F tail h); (rewrite (lookup_L tail h) || rewrite (lookup_R tail h));
cbn [Syntax.bind];
cbv [instantiate_levels decl_type decl_params small recAt recursor recTy
  ctorL ctorR LimitGate.ctor atL atR motive over_index appB selector eT subst_levels
  subst_level lookup_level u map];
rewrite name_eqb_refl; cbn [Syntax.bind];
rewrite whnf_pi; cbn [Syntax.bind];
cbv [here push_binding empty_context free_context bound_context binding_type nth_error lift Nat.leb Nat.add
  plug atL atR motive over_index appB selector eT subst_levels subst_level lookup_level
  u map];
rewrite name_eqb_refl; cbn [Syntax.bind application_type_defeq EagerPolicy.is_eager_reduce_argument];
(rewrite defeq_alpha by (lazy -[level_eqb]; try rewrite e; reflexivity)); cbn [Syntax.bind require]; cbv [instantiate subst lift Nat.leb Nat.ltb Nat.eqb Init.Nat.pred Nat.sub Nat.add];
rewrite whnf_pi; cbn [Syntax.bind application_type_defeq EagerPolicy.is_eager_reduce_argument];
(rewrite defeq_alpha by (lazy -[level_eqb]; try rewrite e; reflexivity)); cbn [Syntax.bind require]; cbv [instantiate subst lift Nat.leb Nat.ltb Nat.eqb Init.Nat.pred Nat.sub Nat.add];
rewrite whnf_pi; cbn [Syntax.bind application_type_defeq EagerPolicy.is_eager_reduce_argument];
(rewrite defeq_alpha by (lazy -[level_eqb]; try rewrite e; reflexivity)); cbn [Syntax.bind require]; cbv [instantiate subst lift Nat.leb Nat.ltb Nat.eqb Init.Nat.pred Nat.sub Nat.add];
rewrite whnf_pi; cbn [Syntax.bind application_type_defeq EagerPolicy.is_eager_reduce_argument];
rewrite h; cbn [Syntax.bind];
repeat (rewrite whnf_sort by exact h; cbn [Syntax.bind application_type_defeq EagerPolicy.is_eager_reduce_argument]);
(rewrite defeq_alpha by (lazy -[level_eqb]; try rewrite e; reflexivity)); cbn [Syntax.bind require]; cbv [instantiate subst lift Nat.leb Nat.ltb Nat.eqb Init.Nat.pred Nat.sub Nat.add];
rewrite whnf_pi; cbn [Syntax.bind application_type_defeq EagerPolicy.is_eager_reduce_argument]).
all: reflexivity.
Qed.

Print Assumptions call_step.
