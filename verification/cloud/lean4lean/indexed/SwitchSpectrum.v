(** Every integer in the public fuel interval occurs, even when the
    unselected child at every node would run out of fuel forever. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Scope WeakHead LabelledProgram CallReader
  ArrowReader ArrowMachine BodyChecks NestedCore JointPatterns JointNormal
  SwitchKey SwitchTree SwitchImage SwitchSteps.
From Joint Require Reduction.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import SwitchBounds.

Definition loop := Arrows.label (fun _ : unit => leaf 0) Reduction.omega.
Fixpoint shield h t :=
  match h with
  | 0 => program_at t
  | S n => pick true (shield n t) (program_at loop)
  end.

Lemma unused : forall f, whnf f ds [] slot (emit Batched.leaves loop) = Decline OutOfFuel.
Proof.
  assert (sc : Arrows.scoped 1 loop) by (cbn;intuition lia).
  apply (proj1 (runs_out ds local sc rd)). unfold loop,forget. rewrite roundtrip.
  rewrite (halts_exact venv_empty 0 vpat_empty []). intros [Y [r nf]].
  exact (all_omega_diverges r nf).
Qed.

Lemma trace h t : Arrows.scoped 1 t ->
  well 1 (shield h t) /\ height (shield h t) = h /\ chosen (shield h t) = t.
Proof.
  intro sc. induction h;[auto|].
  destruct IHh as [ok [sz sel]].
  assert (div : well 1 (program_at loop)) by (cbn;intuition lia).
  exact (conj (conj ok div) (conj (f_equal S sz) sel)).
Qed.

Definition delay h m := match h with 0 => m | _ => 2*h+Nat.max 3 m end.

Lemma lift_time h t m y : Arrows.scoped 1 t ->
  (forall k, whnf k ds [] slot (emit Batched.leaves t) = timed m k y) ->
  forall f, whnf f ds [] slot (code Batched.leaves (shield h t)) = timed (delay h m) f y.
Proof.
  intros sc run f. destruct (trace h sc) as [ok [len endpt]].
  rewrite (@SwitchTree.public [] slot 1 _ _ _ local rd ok),len,endpt,run.
  destruct h as [|h];[now rewrite Nat.sub_0_r|].
  unfold delay,guard,timed.
  destruct (Nat.leb_spec (2*S h+3) f),(Nat.leb_spec m (f-2*S h)),
    (Nat.leb_spec (2*S h + Nat.max 3 m) f);try lia;reflexivity.
Qed.

Lemma invert h n f : low h n <= f <= high h n ->
  exists m, low 0 n <= m <= high 0 n /\ delay h m = f.
Proof.
  destruct h as [|h];[intro h;now exists f|].
  unfold low,high,delay. intro cap.
  exists (Nat.min (n+2) (f-2*S h)). destruct n;lia.
Qed.

Definition realizes E U G h n f :=
  exists t X Y y, Arrows.scoped 1 t /\
    read [] 1 (code Batched.leaves (shield h t)) = Some X /\
    steps ds (4*h+n) X Y /\ VWHNF E U (rules ds) G Y /\
    forall j, whnf j ds [] slot (code Batched.leaves (shield h t)) = timed f j y.

Theorem spectrum E U G h n f :
  realizes E U G h n f <-> low h n <= f <= high h n.
Proof.
  split.
  - intros (t & X & Y & y & sc & r & path & nf & time).
    destruct (trace h sc) as [ok [len endpt]].
    rewrite <-len in path |- *.
    exact (@active_bounds [] slot 1 _ _ _ local rd ok n f y X Y E U G r path nf time).
  - intro cap. destruct (invert cap) as [m [room <-]].
    destruct (interval room) as [t [v [y [sc [p [nf run]]]]]].
    destruct (trace h sc) as [ok [len endpt]].
    destruct (SwitchTree.readable rd ok) as [X rx].
    destruct (proj2 (lengths E U G (4*h+n) rd ok rx)
      ltac:(rewrite len,endpt;exists n,v;auto)) as [Y [path normal]].
    exists t,X,Y,y. exact (conj sc (conj rx (conj path (conj normal (lift_time h sc run))))).
Qed.

Print Assumptions unused.
Print Assumptions trace.
Print Assumptions lift_time.
Print Assumptions invert.
Print Assumptions spectrum.
