(** Costs of program guards. A bare tag and a lambda take one unit
    after the beta batches. An applied tag takes two and is a miss. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader ArrowReader ArrowMachine TwinStep TwinCore
  BodyChecks Arrows WeakHead LabelledProgram.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import ExecutableIota NestedCore NestedPlan MixedReflect
  LimitDecl LimitGate TwinTyped SwitchKey SwitchTree SwitchImage ReadSubWhnf DecisionPaint.
From Joint Require Reopen.

Definition ends t u := VRTClosure labelled_wh t u /\
  forall z, ~wh_step (forget u) z.
Definition answer (u:tm tree) := match u with
  | var i => Some (i =? 0)
  | _ => None
  end.

Lemma ends_iff t : (exists u, ends t u) <-> wh_halts (forget t).
Proof.
  split.
  - intros [u [r nf]]. exists (forget u). rewrite forget_image.
    split;[now exists u|assumption].
  - intros [x [r nf]]. rewrite forget_image in r. destruct r as [u [r <-]]. now exists u.
Qed.

Lemma head p t : forall xs,
  (exists b ys, core_spine (test p t) xs = (TwinStep.ctor b one,ys ++ xs)) \/
  (exists n bi a h ys, core_spine (test p t) xs = (ELam n bi a h,ys ++ xs)).
Proof.
  induction t;intro xs.
  - left. exists (i =? 0),[]. reflexivity.
  - right. exists NameAnon,BDefault,(etch p a),(paint 1 (raise p) t),[]. reflexivity.
  - destruct (IHt1 (test p t2::xs)) as [(b & ys & s)|(n & bi & a & h & ys & s)].
    + left. exists b,(ys ++ [test p t2]). rewrite <-app_assoc. exact s.
    + right. exists n,bi,a,h,(ys ++ [test p t2]). rewrite <-app_assoc. exact s.
Qed.

Lemma action p t : tag_of (test p t) = answer t.
Proof.
  destruct t as [i|a h|x y];[destruct i;reflexivity|reflexivity|].
  unfold tag_of. unfold test. cbn [paint core_spine].
  destruct (head p x [test p y]) as [(b & ys & s)|(n & bi & a & h & ys & s)];
    unfold test in s;rewrite s; destruct ys;reflexivity.
Qed.

Definition inert e := core_reduce_native e = Accept None /\
  forall ps, core_unfold ds ps e = Accept None.

Lemma safe_native e b xs :
  core_spine e [] = (TwinStep.ctor b one,xs) -> core_reduce_native e = Accept None.
Proof.
  destruct e;try reflexivity. destruct e1;try reflexivity.
  destruct l;[discriminate|reflexivity].
Qed.

Lemma endpoint p t : (forall z, ~wh_step (forget t) z) ->
  inert (test p t) /\ exists r, r <= 1 /\ forall ps g,
    profile ds ps g (test p t) (test p t) r.
Proof.
  intro normal. pose proof (proj2 (test_normal p t) normal) as nf.
  destruct (head p t []) as [(b & ys & s)|(n & bi & a & h & ys & s)];
    rewrite app_nil_r in s;pose proof (Reopen.spine_rebuild s) as eq.
  - split.
    + split;[exact (safe_native s)|]. intro ps. unfold core_unfold.
      rewrite s. destruct b; reflexivity.
    + change (core_apps (TwinStep.ctor b one) ys = test p t) in eq.
      rewrite <-eq. destruct ys as [|x xs].
      * exists 0. split;[lia|]. intros ps g k. destruct b;reflexivity.
      * exists 1. split;[lia|]. intros ps g. destruct b.
        -- exact (@idle ds ps g nameL [one] x xs ctorL eq_refl (or_introl I)).
        -- exact (@idle ds ps g nameR [one] x xs ctorR eq_refl (or_introl I)).
  - change (core_apps (ELam n bi a h) ys = test p t) in eq.
    rewrite <-eq in nf |- *. destruct ys as [|x xs].
    + split;[split;reflexivity|]. exists 0. split;[lia|]. intros ps g k;reflexivity.
    + exfalso. exact (nf _ (raw_spine xs (raw_root n bi a h x))).
Qed.

Lemma finish k ps g e :
  (core (S k) ds ps g e = Decline OutOfFuel \/
    exists h, core (S k) ds ps g e = Accept h /\ inert h) ->
  whnf_method (checker (S k) ds ps) g e = core (S k) ds ps g e.
Proof.
  intro h0. change (whnf_loop (whnf_round_limit NormalReduction) (checker k ds ps) k ds ps g e =
    core (S k) ds ps g e).
  destruct h0 as [bad|(h & run & hook & endpt)].
  - rewrite bad. rewrite expand_core in bad. unfold whnf_loop.
    apply run_whnf_rounds_decline. unfold whnf_round_step. now rewrite bad.
  - rewrite run. apply first_round. rewrite (@outer ds ps g h k e eq_refl hook run).
    unfold finish_whnf_unfold. now rewrite endpt.
Qed.

Lemma cost p t u : ends t u ->
  exists m, forall ps g k,
    whnf_method (checker (S k) ds ps) g (test p t) = timed m k (test p u).
Proof.
  intros [path nf].
  assert (r : VRTClosure raw (test p t) (test p u)) by
    (rewrite test_image;now exists u).
  destruct (ArrowMachine.count_path r) as [n c].
  destruct (batch_cost c (proj2 (test_normal p u) nf)) as [a [_ eq]].
  destruct (endpoint p nf) as [stop [b [_ work]]].
  exists (a+b). intros ps g k.
  assert (run : core (S k) ds ps g (test p t) = timed (a+b) k (test p u)).
  { rewrite eq. destruct (le_dec a k).
    - replace (S k-a) with (S (k-a)) by lia. rewrite work.
      unfold timed. destruct (Nat.leb_spec b (k-a)),(Nat.leb_spec (a+b) k);try lia;reflexivity.
    - replace (S k-a) with 0 by lia. unfold timed. destruct (Nat.leb_spec (a+b) k);[lia|reflexivity]. }
  rewrite finish;[exact run|]. rewrite run. unfold timed.
  destruct (_ <=? _);[right;eauto|now left].
Qed.

(** Constructive inversion at finite fuel. No decision procedure for
    normalization is used. *)
Lemma attempt e ps g : forall f, core f ds ps g e = Decline OutOfFuel \/
  exists y, VRTClosure raw e y /\ forall z, ~raw y z.
Proof.
  assert (dec : forall x, (exists y, raw x y) \/ (forall y, ~raw x y)).
  { intro x. induction x;try solve [right;intros y s;inversion s].
    destruct IHx1 as [[y step]|nf].
    - left. exists (EApp y x2). now apply raw_app.
    - destruct x1;try solve [right;intros y s;inversion s;subst;eapply nf;eassumption].
      left;eexists;constructor. }
  intro f. revert e. induction f as [|f ih];intro e;[now left|].
  destruct (dec e) as [[x step]|nf];[|right;exists e;split;[constructor|assumption]].
  destruct (raw_advance step) as [z [rest go]]. rewrite go.
  destruct (ih z) as [bad|[y [r nf]]];[now left|].
  right. exists y. exact (conj (VRTC_head step (VRTC_trans rest r)) nf).
Qed.

Theorem demand p t ps g k :
  whnf_method (checker (S k) ds ps) g (test p t) = Decline OutOfFuel \/
  exists u, ends t u.
Proof.
  destruct (attempt (test p t) ps g (S k)) as [bad|[y [r nf]]].
  - left. rewrite finish;[exact bad|now left].
  - rewrite test_image in r. destruct r as [u [r ->]]. right. exists u.
    exact (conj r (proj1 (test_normal p u) nf)).
Qed.

Print Assumptions ends_iff.
Print Assumptions head.
Print Assumptions action.
Print Assumptions safe_native.
Print Assumptions endpoint.
Print Assumptions finish.
Print Assumptions cost.
Print Assumptions attempt.
Print Assumptions demand.
