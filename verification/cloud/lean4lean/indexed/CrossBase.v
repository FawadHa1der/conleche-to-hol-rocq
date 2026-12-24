(** Expressions in the context of a motive and its two minors, at an arbitrary universe expression. The tail is the prior executable environment. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive SemanticModel
  UniverseSoundness DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank CallReader LimitDecl LimitTelescope LimitDependent
  LimitRaised LimitProject FibreGate LimitGate DualOpen DualReader DualChecks.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition plug v := subst_levels [alpha] [v].
Definition here v :=
  push_binding (push_binding (push_binding empty_context
    (plug v (motive LZero)) None) (plug v atL) None) (plug v atR) None.
Definition program v b i := plug v (lhs b i).
Definition output v b i := plug v (EApp (EApp (EBVar 2) (index i)) (DualOpen.ctor b)).
Definition call tail ps n v b i := infer n (block ++ tail) ps (here v) (program v b i).
Definition compare tail ps n v b i :=
  check_defeq n (block ++ tail) ps (here v) (program v b i) (reduct b).
Definition raw tail ps n v b i :=
  defeq n (block ++ tail) ps (here v) (program v b i) (reduct b).
Lemma infer_step_eq n env ps g e :
  infer (S n) env ps g e = infer_step (checker n env ps) n env ps true g e.
Proof. reflexivity. Qed.
Lemma head_step_eq n env ps g x y :
  defeq_method (checker (S n) env ps) g x y = defeq_step (checker n env ps) n env ps g x y.
Proof. reflexivity. Qed.
Lemma whnf_pi n env ps g a bi A B :
  whnf_method (checker (S n) env ps) g (EPi a bi A B) = Accept (EPi a bi A B).
Proof. reflexivity. Qed.
Lemma once n env ps g x y :
  whnf_core_step (checker n env ps) n env ps false g x = Accept y ->
  core_reduce_native y = Accept None ->
  core_reduce_nat (checker n env ps) n env g y = Accept None ->
  core_unfold env ps y = Accept None ->
  (forall a us, y <> EConst a us) ->
  whnf_method (checker (S n) env ps) g x = Accept y.
Proof.
  intros h a b c d.
  assert (step : whnf_round_step (checker n env ps) n env ps g x =
      Accept (WhnfPolicy.WhnfDone y)).
  { unfold whnf_round_step. rewrite h. cbn [Syntax.bind].
    destruct y; try (exfalso; eapply d; reflexivity); rewrite a; cbn [Syntax.bind]; rewrite b; cbn [Syntax.bind]; unfold finish_whnf_unfold; now rewrite c. }
  change (WhnfPolicy.run_whnf_rounds (S (Nat.pred WhnfPolicy.normal_whnf_rounds))
    (whnf_round_step (checker n env ps) n env ps g) x = Accept y).
  cbn [WhnfPolicy.run_whnf_rounds]. now rewrite step.
Qed.
Lemma whnf_sort n env ps g v :
  check_level ps v = Accept tt ->
  whnf_method (checker (S n) env ps) g (ESort v) = Accept (ESort v).
Proof.
  intro h. apply once; try reflexivity; try discriminate. unfold whnf_core_step. now rewrite h.
Qed.
Lemma defeq_alpha n env ps g x y :
  core_alpha_eq x y = true -> defeq_method (checker (S n) env ps) g x y = Accept true.
Proof. intro e. rewrite head_step_eq. unfold defeq_step,core_quick. now rewrite e. Qed.

Lemma lookup_F tail ps v : check_level ps v = Accept tt ->
  get_constant (block ++ tail) ps nameF [v] = Accept small.
Proof.
  intro h. unfold get_constant. cbn [check_levels]. rewrite h. reflexivity.
Qed.
Lemma lookup_L tail ps v : check_level ps v = Accept tt ->
  get_constant (block ++ tail) ps nameL [v] = Accept ctorL.
Proof.
  intro h. unfold get_constant. cbn [check_levels]. rewrite h. reflexivity.
Qed.
Lemma lookup_R tail ps v : check_level ps v = Accept tt ->
  get_constant (block ++ tail) ps nameR [v] = Accept ctorR.
Proof.
  intro h. unfold get_constant. cbn [check_levels]. rewrite h. reflexivity.
Qed.
Lemma lookup_B tail ps v : check_level ps v = Accept tt ->
  get_constant (block ++ tail) ps nameB [v] = Accept indB.
Proof.
  intro h. unfold get_constant. cbn [check_levels]. rewrite h. reflexivity.
Qed.

Print Assumptions infer_step_eq.
Print Assumptions head_step_eq.
Print Assumptions whnf_pi.
Print Assumptions once.
Print Assumptions whnf_sort.
Print Assumptions defeq_alpha.
Print Assumptions lookup_F.
Print Assumptions lookup_L.
Print Assumptions lookup_R.
Print Assumptions lookup_B.
