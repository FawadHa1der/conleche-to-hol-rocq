(** An equivalent nonrecursive view of the resource question on
    the tree. After checking the very last leaf's depth and width,
    scan leaves from the left only up to the first crossed trial. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes EagerPolicy Declarations SemanticModel EnvDeclTheory.
From Joint Require Import Singleton SingletonBridge LimitGate CrossBase
  PrefixMatch PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  BodyChecks BodyConvertedChecks BodyCalc ZeroFuel ConvertSweep ConvertFamily
  Expose AutoGate BinderFuel BinderFuelBase BinderFuelPi BinderFuelResult
  LazyCompare LazyInfer LazyAdmit LazyBatch LazyThreshold LazyFamily
  ResumeCompare ResumeBatch ResumeDelay ResumeCost ResumeFamily ResumePrepare DomainPair DomainAdmit DomainPrepare DomainTree DomainTreeGrade DomainTreeAdmit DomainTreePrepare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint leaves d t : list (nat * trial) :=
  match t with
  | Tip a => [(d,a)]
  | Fork l r => leaves (S d) l ++ leaves (S d) r
  end.

Fixpoint scan f (xs:list (nat * trial)) :=
  match xs with
  | [] => Accept true
  | (d,a) :: ys =>
      if d + 2 + charge a <=? f then
        if good a then scan f ys else Accept false
      else Decline OutOfFuel
  end.

Lemma append f xs ys :
  scan f (xs ++ ys) = cost_pair (scan f xs) (scan f ys).
Proof.
  induction xs as [|[d a] xs ih];[reflexivity|]. cbn [app scan].
  destruct (d + 2 + charge a <=? f),(good a);try reflexivity. exact ih.
Qed.

Theorem scan_cost f t : forall d,
  scan f (leaves d t) =
    if d + S (fee t) <=? f then Accept (agrees t) else Decline OutOfFuel.
Proof.
  induction t as [a|l hl r hr];intro d.
  - cbn [leaves scan fee agrees]. replace (d + 2 + charge a) with (d + S (S (charge a))) by lia.
    destruct (good a);reflexivity.
  - cbn [leaves]. rewrite append,hl,hr. cbn [fee agrees].
    destruct (agrees l).
    + destruct (Nat.leb_spec (S d + S (fee l)) f),(Nat.leb_spec (S d + S (fee r)) f),
        (Nat.leb_spec (d + S (S (Nat.max (fee l) (fee r)))) f);try lia;reflexivity.
    + replace (S d + S (fee l)) with (d + S (S (fee l))) by lia.
      destruct (d + S (S (fee l)) <=? f);reflexivity.
Qed.

Theorem comparison f g t :
  cmp f g (allP src t) (allP dst t) = scan f (leaves 0 t).
Proof. rewrite DomainTree.comparison,scan_cost. reflexivity. Qed.

Lemma rightmost t : forall d, exists prefix k a,
  leaves d t = prefix ++ [(k,a)] /\ d + spine t = k + 3 + width a.
Proof.
  induction t as [a|l hl r hr];intro d.
  - exists [],d,a. split;[reflexivity|cbn [spine];lia].
  - destruct (hr (S d)) as [xs [k [a [p q]]]].
    exists (leaves (S d) l ++ xs),k,a. cbn [leaves spine]. rewrite p,app_assoc. split;auto;lia.
Qed.

Lemma last_cost t xs d a :
  leaves 0 t = xs ++ [(d,a)] -> spine t = d + 3 + width a.
Proof.
  intro h. destruct (rightmost t 0) as [ys [k [b [p q]]]].
  rewrite h in p. apply app_inj_tail in p as [_ e]. now injection e as -> ->.
Qed.

Theorem declaration f t xs d a : leaves 0 t = xs ++ [(d,a)] ->
  admit f env (claim t) =
    if d + 3 + width a <=? f then
      (b <- scan f (leaves 0 t) ;; if b then Accept (output t) else Reject TypeMismatch)
    else Decline OutOfFuel.
Proof.
  intro h. rewrite admission,scan_cost. unfold total. rewrite <- (last_cost h).
  change (0 + S (fee t)) with (S (fee t)).
  destruct (Nat.leb_spec (spine t) f), (Nat.leb_spec (S (fee t)) f),
    (Nat.leb_spec (Nat.max (spine t) (S (fee t))) f);try lia;reflexivity.
Qed.

Print Assumptions append.
Print Assumptions scan_cost.
Print Assumptions comparison.
Print Assumptions rightmost.
Print Assumptions last_cost.
Print Assumptions declaration.

Lemma skip f xs d a ys : good a = false ->
  scan f (xs ++ (d,a) :: ys) = scan f (xs ++ [(d,a)]) /\
  scan f (xs ++ [(d,a)]) <> Accept true.
Proof.
  intro bad. rewrite !append. cbn [scan]. rewrite bad.
  destruct (scan f xs) as [[|]| |], (d + 2 + charge a <=? f);split;congruence || discriminate || reflexivity.
Qed.

(** Once a crossed leaf is fixed, any suffix change preserving the
    last depth plus width leaves the entire public response identical,
    including the rejection versus exhaustion boundary. *)
Theorem suffix t u xs d a ys zs p k b q j c :
  good a = false ->
  leaves 0 t = xs ++ (d,a) :: ys -> leaves 0 u = xs ++ (d,a) :: zs ->
  leaves 0 t = p ++ [(k,b)] -> leaves 0 u = q ++ [(j,c)] ->
  k + width b = j + width c ->
  forall f, admit f env (claim t) = admit f env (claim u).
Proof.
  intros bad lt' lu rt ru eq f.
  rewrite (declaration f rt),(declaration f ru),lt',lu.
  replace (k + 3 + width b) with (j + 3 + width c) by lia.
  destruct (@skip f xs d a ys bad) as [ty stop].
  rewrite ty,(proj1 (@skip f xs d a zs bad)).
  destruct (scan f (xs ++ [(d,a)])) as [[|]| |];[contradiction|reflexivity..].
Qed.

Print Assumptions skip.
Print Assumptions suffix.
