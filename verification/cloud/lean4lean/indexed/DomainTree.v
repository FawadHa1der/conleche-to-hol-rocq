(** Arbitrary finite trees of dependent binder domains.
    In the local context, i points back to the shared P : Prop.
    Entering the right subtree shifts i once, entering the left
    subtree leaves it unchanged. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily ResumePrepare DomainPair DomainAdmit DomainPrepare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive tree := Tip (a:trial) | Fork (l r:tree).

Fixpoint layout (f : trial -> expr) i t :=
  match t with
  | Tip a => under i (f a)
  | Fork l r => node (layout f i l) (layout f (S i) r)
  end.

Fixpoint agrees t :=
  match t with
  | Tip a => good a
  | Fork l r => agrees l && agrees r
  end.

Fixpoint fee t :=
  match t with
  | Tip a => S (charge a)
  | Fork l r => S (if agrees l then Nat.max (fee l) (fee r) else fee l)
  end.

Definition allP f t := node prop (layout f 0 t).

Lemma differs t i : expr_eqb (layout src i t) (layout dst i t) = false.
Proof.
  revert i. induction t;intro i;cbn [layout under node expr_eqb].
  - now rewrite andb_false_r.
  - rewrite IHt1. reflexivity.
Qed.

Lemma lower t : 4 <= fee t.
Proof.
  induction t;cbn [fee].
  - pose proof (minimum a). lia.
  - destruct (agrees t1);lia.
Qed.

Lemma compare_at t f g i :
  cmp f g (layout src i t) (layout dst i t) =
    if fee t <=? f then Accept (agrees t) else Decline OutOfFuel.
Proof.
  revert f g i. induction t as [a|l hl r hr];intros [|n] g i;try reflexivity.
  - apply inside.
  - cbn [layout]. rewrite different,hl,hr by apply differs.
    cbn [fee agrees Nat.leb].
    destruct (agrees l),(Nat.leb_spec (fee l) n),(Nat.leb_spec (fee r) n),
      (Nat.leb_spec (Nat.max (fee l) (fee r)) n);try lia;reflexivity.
Qed.

Theorem comparison f g t :
  cmp f g (allP src t) (allP dst t) =
    if S (fee t) <=? f then Accept (agrees t) else Decline OutOfFuel.
Proof.
  destruct f;[reflexivity|]. unfold allP. rewrite pi_hard;[apply compare_at|reflexivity|apply differs].
Qed.

Lemma predicts t f g i :
  agrees t = true -> fee t <= f -> probe f g (layout src i t) (layout dst i t) = true.
Proof.
  revert f g i. induction t as [a|l hl r hr];intros [|n] g i ok le;cbn [agrees fee] in *;try lia.
  - apply under_ok;auto;lia.
  - apply andb_true_iff in ok as [x y]. rewrite x in le.
    apply binder;[apply hl|apply hr];auto;lia.
Qed.

Theorem route_exact f g t :
  probe f g (allP src t) (allP dst t) = true <->
  agrees t = true /\ S (fee t) <= f.
Proof.
  split.
  - intro h. pose proof (ResumeCompare.route_ok h) as r.
    change (cmp f g (allP src t) (allP dst t) = Accept true) in r.
    rewrite comparison in r. destruct (Nat.leb_spec (S (fee t)) f);[|discriminate].
    injection r as ->. auto.
  - intros [ok le]. pose proof (lower t). destruct f as [|[|n]];try lia.
    apply binder;[reflexivity|]. apply predicts;auto;lia.
Qed.

Print Assumptions differs.
Print Assumptions lower.
Print Assumptions compare_at.
Print Assumptions comparison.
Print Assumptions predicts.
Print Assumptions route_exact.
