(** Compare forall P : Prop, (P -> A) -> P -> B.
    Both uses of P are open. A and B independently vary over the
    delayed comparison family, including opposite selectors. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily ResumePrepare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record trial := Try {
  rounds : nat;
  path : BinderFuel.route;
  width : nat;
  layers : nat;
  good : bool
}.

Definition src a := inferred (width a) (good a).
Definition dst a := goal (rounds a) (path a) (width a) (layers a) (good a).
Definition charge a := cost (rounds a) (path a) (width a) (layers a) (good a).
Definition under i A := node (EBVar i) A.
Definition pair A B := node prop (node (under 0 A) (under 1 B)).
Definition actual a b := pair (src a) (src b).
Definition wanted a b := pair (dst a) (dst b).

Lemma minimum a : 3 + width a <= charge a.
Proof. unfold charge,cost. lia. Qed.

Lemma different n g A B t s : expr_eqb A B = false ->
  cmp (S n) g (node A t) (node B s) =
    cost_pair (cmp n g A B) (cmp n (push_binding g A None) t s).
Proof.
  intro h. unfold cmp,node. rewrite head_step_eq.
  unfold defeq_step,core_quick,core_alpha_eq.
  destruct (core_alpha 256 _ _) as [[] rem] eqn:eq.
  { apply core_alpha_sound in eq. cbn [expr_eqb] in eq. now rewrite h in eq. }
  generalize (checker n env [alpha]). intro rec.
  change (defeq_method (inference_only ?k)) with (defeq_method k).
  destruct (defeq_method rec g A B) as [[|]| |];try reflexivity.
  destruct (defeq_method rec (push_binding g A None) t s);reflexivity.
Qed.

Lemma inside n g i a :
  cmp (S n) g (under i (src a)) (under i (dst a)) =
    if charge a <=? n then Accept (good a) else Decline OutOfFuel.
Proof.
  unfold under. rewrite pi_hard.
  - apply comparison.
  - unfold core_alpha_eq. cbn [core_alpha]. now rewrite Nat.eqb_refl.
  - reflexivity.
Qed.

Definition need a b := 3 + (if good a then Nat.max (charge a) (charge b) else charge a).

Theorem comparison_pair f g a b :
  cmp f g (actual a b) (wanted a b) =
    if need a b <=? f then Accept (good a && good b) else Decline OutOfFuel.
Proof.
  unfold actual,wanted,pair. destruct f as [|[|[|n]]].
  - reflexivity.
  - rewrite pi_hard;reflexivity.
  - rewrite pi_hard,different;reflexivity.
  - rewrite pi_hard,different,!inside by reflexivity.
    unfold need. cbn [Nat.leb Nat.add].
    destruct (good a), (Nat.leb_spec (charge a) n), (Nat.leb_spec (charge b) n),
      (Nat.leb_spec (Nat.max (charge a) (charge b)) n);try lia;reflexivity.
Qed.

Print Assumptions minimum.
Print Assumptions different.
Print Assumptions inside.
Print Assumptions comparison_pair.

Lemma binder n g A B t s :
  probe n g A B = true ->
  probe n (push_binding g A None) t s = true ->
  probe (S n) g (node A t) (node B s) = true.
Proof.
  unfold probe. intros l r. cbn [ResumeCompare.route]. destruct (core_alpha_eq _ _);[reflexivity|].
  cbn [binds node]. now rewrite l,r.
Qed.

Lemma under_ok i a n g :
  good a = true -> charge a <= n ->
  probe (S n) g (under i (src a)) (under i (dst a)) = true.
Proof.
  intros ok le. apply binder.
  - pose proof (minimum a). destruct n;[lia|].
    apply ResumeCompare.extends,LazyThreshold.fresh.
    unfold core_alpha_eq. cbn [core_alpha]. now rewrite Nat.eqb_refl.
  - apply route_exact. auto.
Qed.

Theorem pair_exact a b f g :
  probe f g (actual a b) (wanted a b) = true <->
  good a = true /\ good b = true /\ 3 + Nat.max (charge a) (charge b) <= f.
Proof.
  split.
  - intro h. pose proof (ResumeCompare.route_ok h) as r.
    change (cmp f g (actual a b) (wanted a b) = Accept true) in r.
    rewrite comparison_pair in r. unfold need in r.
    destruct (Nat.leb_spec (3 + (if good a then Nat.max (charge a) (charge b) else charge a)) f);[|discriminate].
    destruct (good a),(good b);try discriminate;auto.
  - intros [l [r le]]. destruct f as [|[|[|n]]];try lia.
    apply binder;[reflexivity|]. apply binder;apply under_ok;auto;lia.
Qed.

Print Assumptions binder.
Print Assumptions under_ok.
Print Assumptions pair_exact.
