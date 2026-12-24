(** The two intermediate comparisons share a single selector test. None represents a constructor type. Some b represents a motive result. *)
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
Definition view v (k:option bool) i :=
  match k with None => fibre v i | Some b => output v b i end.
Section K.
Context {ps:list name} {v:level} (h:check_level ps v = Accept tt)
  (e:level_eqb v v = true) (tail:environment) (k:option bool) (i:bool).
Let E := block ++ tail.
Let g := here v.
Let x := view v k i.
Let y := view v k (negb i).

Lemma distinct : core_alpha_eq x y = false.
Proof. unfold x,y. destruct k as [b|],i; lazy -[level_eqb]; rewrite e; reflexivity. Qed.

Lemma infer_view n : infer_type_method (checker (2+n) E ps) g x = Accept (ESort LZero).
Proof.
  unfold x, E, g. cbn [Nat.add]. rewrite infer_only_step. destruct k as [b|].
  - reflexivity.
  - cbn [view fibre infer_step]. rewrite (lookup_B tail h). reflexivity.
Qed.
Lemma unroll n : whnf_core_method (inference_only (checker (2+n) E ps)) true g x = Accept x.
Proof.
  unfold x, E, g. destruct k as [b|].
  - reflexivity.
  - cbn [Nat.add]. rewrite core_step.
    cbn [view fibre whnf_core_step core_spine].
    change (whnf_core_method (checker (S n) (block ++ tail) ps) true (here v) (EConst nameB [v])) with
      (dummy <- get_constant (block ++ tail) ps nameB [v] ;; Accept (EConst nameB [v])).
    rewrite (lookup_B tail h). reflexivity.
Qed.
Lemma quick n rec : core_quick rec n g x y = Accept None.
Proof. unfold core_quick. rewrite distinct. unfold x,y. destruct k; reflexivity. Qed.
Lemma stuck n rec : core_lazy_delta (S n) rec n E ps g x y = Accept (ConversionStuck x y).
Proof.
  cbn [core_lazy_delta]. rewrite quick.
  assert (offset: core_offset rec E g x y = Accept None).
  { unfold core_offset. destruct (core_nat_ready E); unfold x,y; destruct k; reflexivity. }
  rewrite offset. unfold x,y. destruct k; [reflexivity|].
  unfold E, core_unfold. cbn [view fibre core_spine]. rewrite (lookup_B tail h). reflexivity.
Qed.
Lemma finish n rec : core_finish_conversion rec n E ps g x y = compare_after_whnf rec n E g x y.
Proof. unfold x,y. destruct k; reflexivity. Qed.

Lemma ignore_types n :
  let rec := inference_only (checker (2+n) E ps) in
  core_proof_irrel rec (2+n) g x y = Accept None /\
  compare_after_whnf rec (2+n) E g x y = core_compare_fallback rec (2+n) E g x y.
Proof.
  cbv zeta. unfold core_proof_irrel, compare_after_whnf, sort_of. rewrite distinct.
  cbn [infer_method inference_only]. rewrite infer_view. cbn [Syntax.bind].
  split; [reflexivity|]. unfold x,y. destruct k; reflexivity.
Qed.
Lemma false_tail n rec :
  core_structure_eta rec E g x y = Accept false /\
  core_structure_eta rec E g y x = Accept false /\
  core_try_string_expansion rec g x y = Accept None /\
  core_unit_like (inference_only (checker (2+n) E ps)) E g x y = Accept false.
Proof.
  unfold core_unit_like. cbn [inference_only infer_method]. rewrite infer_view.
  unfold x,y. destruct k; repeat split; reflexivity.
Qed.
Lemma heads n :
  compare_heads (inference_only (checker (S n) E ps)) (S n) E g x y =
    defeq_method (checker (S n) E ps) g (selector v (arm i)) (selector v (arm (negb i))).
Proof.
  unfold x,y, E. destruct k as [b|].
  all: cbv [view fibre output plug index selector DualOpen.ctor subst_levels subst_level lookup_level map u];
    try rewrite name_eqb_refl; cbn [fibre compare_heads core_spine length Nat.eqb inference_only defeq_method].
  all: rewrite defeq_alpha by (lazy -[level_eqb]; try rewrite e; reflexivity);
    cbn [Syntax.bind]; unfold core_compare_args_cheap_first; try destruct b;
    cbn [Syntax.bind core_compare_args_filtered core_is_cheap_arg
      andb Bool.eqb inference_only defeq_method].
  all: cbn [Syntax.bind core_compare_args_filtered core_is_cheap_arg andb Bool.eqb inference_only defeq_method].
  all: try (rewrite defeq_alpha by (lazy -[level_eqb]; try rewrite e; reflexivity)).
  all: cbn [Syntax.bind core_compare_args_filtered core_is_cheap_arg andb Bool.eqb inference_only defeq_method].
  all: lazymatch goal with |- _ = ?r => destruct r as [[|]|err|reason] eqn:result end.
  all: reflexivity.
Qed.
End K.
Definition crossed tail ps n v k i :=
  defeq_method (checker n (block ++ tail) ps) (here v) (view v k i) (view v k (negb i)).
Lemma view_step ps v (h:check_level ps v = Accept tt) (e:level_eqb v v = true)
    tail k i n :
  crossed tail ps (3+n) v k i =
    defeq_method (checker (2+n) (block ++ tail) ps) (here v) (selector v (arm i))
      (selector v (arm (negb i))).
Proof.
  unfold crossed. change (3+n) with (S (2+n)). rewrite head_step_eq. unfold defeq_step.
  set (r := inference_only (checker (2+n) (block ++ tail) ps)).
  assert (true_test : core_true_shortcut r (block ++ tail) (here v)
    (view v k i) (view v k (negb i)) = Accept false) by (destruct k; reflexivity).
  destruct (@ignore_types ps v h e tail k i n) as [a b].
  rewrite (quick e), true_test. unfold r. rewrite a. cbn [Syntax.bind].
  rewrite !(@unroll ps v h tail k _ n). cbn [Syntax.bind].
  rewrite (@stuck ps v h e tail k i _ _). cbn [Syntax.bind].
  rewrite finish,b. unfold core_compare_fallback.
  change (2+n) with (S (S n)). rewrite (@heads ps v e tail k i (S n)).
  destruct (@false_tail ps v h tail k i n r) as [c [d [f j]]].
  unfold r in c,d,f. change (2+n) with (S (S n)) in c,d,f. rewrite c,d,f.
  lazymatch goal with |- _ = ?t => destruct t as [[|]|err|reason] end;
    first [reflexivity|exact j].
Qed.

Lemma view_high ps v (h:check_level ps v = Accept tt) (e:level_eqb v v = true)
    tail k i n : crossed tail ps (6+n) v k i = level_equiv (S n) v LZero.
Proof.
  change (6+n) with (3+(3+n)). rewrite (@view_step ps v h e tail k i (3+n)). apply sel_compare; assumption.
Qed.

Print Assumptions distinct.
Print Assumptions infer_view.
Print Assumptions unroll.
Print Assumptions quick.
Print Assumptions stuck.
Print Assumptions finish.
Print Assumptions ignore_types.
Print Assumptions false_tail.
Print Assumptions heads.
Print Assumptions view_step.
Print Assumptions view_high.
