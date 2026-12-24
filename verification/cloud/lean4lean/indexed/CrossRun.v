(** In contrast to conversion, weak-head evaluation never tests
    the selector. The constructor suffices to choose the branch. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive SemanticModel
  UniverseSoundness DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank CallReader LimitDecl LimitTelescope LimitDependent
  LimitRaised LimitProject FibreGate LimitGate DualOpen DualReader DualChecks.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import CrossBase.
From Joint Require Import CrossSelector CrossCall.
From Joint Require Import CrossView CrossLevel.
From Joint Require Import CrossInfer.
Lemma round_whnf n env ps g x z :
  whnf_round_step (checker n env ps) n env ps g x = Accept (WhnfPolicy.WhnfDone z) ->
  whnf_method (checker (S n) env ps) g x = Accept z.
Proof.
  intro h. change (WhnfPolicy.run_whnf_rounds (S (Nat.pred WhnfPolicy.normal_whnf_rounds))
    (whnf_round_step (checker n env ps) n env ps g) x = Accept z).
  cbn [WhnfPolicy.run_whnf_rounds]. now rewrite h.
Qed.
Section Run.
Context {ps:list name} {v:level} (h:check_level ps v = Accept tt)
    (tail:environment) (b i:bool).
Let env := block ++ tail.
Let g := here v.
Definition major := plug v (DualOpen.ctor b).
Lemma major_ok n :
  whnf_method (checker (S n) env ps) g major = Accept major.
Proof.
  apply round_whnf. unfold whnf_round_step, finish_whnf_unfold, core_unfold.
  unfold major, env. destruct b.
  - change (plug v (DualOpen.ctor true)) with (EConst nameL [v]).
    cbn [whnf_core_step core_spine]. rewrite (lookup_L tail h). cbn [Syntax.bind core_spine].
    rewrite (lookup_L tail h). reflexivity.
  - change (plug v (DualOpen.ctor false)) with (EConst nameR [v]).
    cbn [whnf_core_step core_spine]. rewrite (lookup_R tail h). cbn [Syntax.bind core_spine].
    rewrite (lookup_R tail h). reflexivity.
Qed.
Lemma head_ok n :
  whnf_core_method (checker (S n) env ps) false g (EConst nameF [v]) =
    Accept (EConst nameF [v]).
Proof.
  change ((d <- get_constant env ps nameF [v] ;; Accept (EConst nameF [v])) = Accept (EConst nameF [v])).
  unfold env. now rewrite (lookup_F tail h).
Qed.
Lemma fires n :
  core_reduce_recursor (checker (S n) env ps) (S n) env g (program v b i) =
  Accept (Some (core_apps (plug v (branch LZero (arm b))) [EBVar 2;EBVar 1;EBVar 0])).
Proof.
  cbv [program plug lhs DualOpen.ctor subst_levels subst_level lookup_level u map].
  rewrite name_eqb_refl.
  unfold core_reduce_recursor. cbn [core_spine].
  set (args := [EBVar 2;EBVar 1;EBVar 0]).
  assert (d:find_decl nameF env = Some small) by reflexivity.
  rewrite d. cbn [small recAt recursor decl_kind_of rec_num_params rec_num_motives
    rec_num_minors rec_num_indices Nat.add nth_error decl_type recTy core_major_induct over_index].
  unfold core_to_constructor.
  change (EConst (if b then nameL else nameR) [v]) with major.
  rewrite major_ok. unfold major. destruct b; reflexivity.
Qed.
Lemma rec_step n :
  whnf_core_step (checker (S n) env ps) (S n) env ps false g (program v b i) =
    whnf_core_method (checker (S n) env ps) false g
      (core_apps (plug v (branch LZero (arm b))) [EBVar 2;EBVar 1;EBVar 0]).
Proof.
  unfold whnf_core_step.
  assert (spine : core_spine (program v b i) [] =
      (EConst nameF [v],[EBVar 2;EBVar 1;EBVar 0;plug v (index i);major])) by reflexivity.
  rewrite spine, head_ok. cbn [Syntax.bind].
  change (core_apps (EConst nameF [v]) [EBVar 2;EBVar 1;EBVar 0;plug v (index i);major]) with (program v b i).
  assert (q : core_reduce_quotient (checker (S n) env ps) env g (program v b i) = Accept None)
    by reflexivity.
  rewrite q. cbn [Syntax.bind]. now rewrite fires.
Qed.
Theorem reduction n : whnf n env ps g (program v b i) =
  if 3 <=? n then Accept (reduct b) else Decline OutOfFuel.
Proof.
  destruct n as [|[|[|n]]]; [reflexivity|reflexivity| |].
  - unfold whnf. rewrite (eq_refl:core_supported env (program v b i) = true).
    change (WhnfPolicy.run_whnf_rounds (S (Nat.pred WhnfPolicy.normal_whnf_rounds))
      (whnf_round_step (checker 1 env ps) 1 env ps g) (program v b i) = Decline OutOfFuel).
    apply WhnfPolicy.run_whnf_rounds_decline. unfold whnf_round_step.
    rewrite rec_step. destruct b; reflexivity.
  - unfold whnf. rewrite (eq_refl:core_supported env (program v b i) = true).
    apply once; try reflexivity; try discriminate.
    rewrite rec_step. destruct b; reflexivity.
Qed.
End Run.

Print Assumptions round_whnf.
Print Assumptions major_ok.
Print Assumptions head_ok.
Print Assumptions fires.
Print Assumptions rec_step.
Print Assumptions reduction.
