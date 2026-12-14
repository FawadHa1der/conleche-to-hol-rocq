(** Finite bounds for the x64 effect semantics. A tick may ask for
    several undefined flags, but each such choice has just two cases.
    Invalid instructions and external accesses are failures, never
    successful leaves of the execution tree. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From ConLeche Require Import X64.
Import X64.
Open Scope nat_scope.
Unset Implicit Arguments.
Module X64ExecutionBound.

Inductive Terminates (tick : state -> effect state) (Q : state -> Prop) : state -> Prop :=
| stops : forall s, Q s -> Terminates tick Q s
| advances : forall s (P : state -> Prop), All P (tick s) ->
    (forall t, P t -> Terminates tick Q t) -> Terminates tick Q s.

Fixpoint Within (tick : state -> effect state) (Q : state -> Prop)
    (n : nat) (s : state) {struct n} : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k => Q s \/ All (Within tick Q k) (tick s)
  end.

Lemma within_next tick Q n :
  forall s, Within tick Q n s -> Within tick Q (Datatypes.S n) s.
Proof.
  induction n as [|n IH]; intros s Run.
  - left. exact Run.
  - destruct Run as [Stop|Step]; [left; exact Stop|right].
    eapply All_mono; [exact IH|exact Step].
Qed.

Lemma within_mono tick Q n m :
  n <= m -> forall s, Within tick Q n s -> Within tick Q m s.
Proof.
  intro Bound. induction Bound as [|m Bound IH].
  - intros s Run. exact Run.
  - intros s Run. apply within_next. exact (IH s Run).
Qed.

(** The successor predicate in [advances] could describe infinitely
    many states. Only the actual outcomes of this tick matter. Maxima
    at undefined flags combine their bounds constructively. *)
Lemma effect_bound tick Q (e : effect state) :
  All (fun t => exists n, Within tick Q n t) e ->
  exists n, All (Within tick Q n) e.
Proof.
  induction e as [t| |a n body IH|a n body IH|a p body IH|
    m a n k IH|m a n v k IH|k IH]; cbn [All].
  - intro H. exact H.
  - contradiction.
  - exact IH.
  - exact IH.
  - exact IH.
  - contradiction.
  - contradiction.
  - intro Both.
    destruct (IH true (Both true)) as [a Left].
    destruct (IH false (Both false)) as [b Right].
    exists (Nat.max a b). intros [|].
    + eapply All_mono; [|exact Left].
      exact (within_mono tick Q a (Nat.max a b) (Nat.le_max_l a b)).
    + eapply All_mono; [|exact Right].
      exact (within_mono tick Q b (Nat.max a b) (Nat.le_max_r a b)).
Qed.

Theorem terminates_bounded tick Q s :
  Terminates tick Q s -> exists bound, Within tick Q bound s.
Proof.
  intro Run. induction Run as [s Stop|s P Step Next IH].
  - exists 0. exact Stop.
  - assert (Bounds : All (fun t => exists n, Within tick Q n t) (tick s)).
    { eapply All_mono; [exact IH|exact Step]. }
    destruct (effect_bound tick Q (tick s) Bounds) as [n Bound].
    exists (Datatypes.S n). right. exact Bound.
Qed.

Theorem bounded_terminates tick Q bound :
  forall s, Within tick Q bound s -> Terminates tick Q s.
Proof.
  induction bound as [|n IH]; intros s Run.
  - apply stops. exact Run.
  - destruct Run as [Stop|Step].
    + apply stops. exact Stop.
    + eapply advances; [exact Step|exact IH].
Qed.

(** Consume a single stream across the whole execution. Only an
    [Undefined] node consumes a bit. A failed access has no result. *)
Definition Bits := nat -> bool.
Fixpoint choose (e : effect state) (bits : Bits) {struct e} : option (state * Bits) :=
  match e with
  | Done t => Some (t,bits)
  | Invalid | ExternalLoad _ _ _ _ | ExternalStore _ _ _ _ _ => None
  | ReadAccess _ _ body | WriteAccess _ _ body | ExecAccess _ _ body =>
      choose body bits
  | Undefined k => choose (k (bits 0)) (fun i => bits (Datatypes.S i))
  end.

Lemma choose_spec P (e : effect state) :
  All P e <-> forall bits, exists t rest, choose e bits = Some (t,rest) /\ P t.
Proof.
  induction e as [t| |a n body IH|a n body IH|a p body IH|
    m a n k IH|m a n v k IH|k IH]; cbn [All choose].
  - split.
    + intros Post bits. exists t, bits. exact (conj eq_refl Post).
    + intro Every. destruct (Every (fun _ => false)) as [u [rest [Same Post]]].
      inversion Same. subst. exact Post.
  - split; [contradiction|]. intro Every.
    destruct (Every (fun _ => false)) as [u [rest [Fail _]]]. discriminate.
  - exact IH.
  - exact IH.
  - exact IH.
  - split; [contradiction|]. intro Every.
    destruct (Every (fun _ => false)) as [u [rest [Fail _]]]. discriminate.
  - split; [contradiction|]. intro Every.
    destruct (Every (fun _ => false)) as [u [rest [Fail _]]]. discriminate.
  - split.
    + intros Both bits. exact (proj1 (IH (bits 0)) (Both (bits 0))
        (fun i => bits (Datatypes.S i))).
    + intros Every b. apply (proj2 (IH b)). intro bits.
      exact (Every (fun i => match i with O => b | Datatypes.S j => bits j end)).
Qed.

(** Run exactly [steps] ticks. This evaluator neither calls nor decides
    [Q]. A witness specifies how many ticks to run for the chosen bits. *)
Fixpoint drive (tick : state -> effect state) (steps : nat) (s : state)
    (bits : Bits) {struct steps} : option (state * Bits) :=
  match steps with
  | O => Some (s,bits)
  | Datatypes.S k =>
      match choose (tick s) bits with
      | Some (t,rest) => drive tick k t rest
      | None => None
      end
  end.

Lemma within_execution tick Q bound :
  forall s, Within tick Q bound s ->
  forall bits, exists steps t rest,
    steps <= bound /\ drive tick steps s bits = Some (t,rest) /\ Q t.
Proof.
  induction bound as [|n IH]; intros s Run bits.
  - exists 0, s, bits. split; [apply Nat.le_refl|]. exact (conj eq_refl Run).
  - destruct Run as [Stop|Step].
    + exists 0, s, bits. split; [apply Nat.le_0_l|]. exact (conj eq_refl Stop).
    + destruct (proj1 (choose_spec (Within tick Q n) (tick s)) Step bits)
        as [u [more [Choice Later]]].
      destruct (IH u Later more) as [steps [t [rest [Bound [Exec Post]]]]].
      exists (Datatypes.S steps), t, rest. split.
      * now apply le_n_S.
      * cbn [drive]. rewrite Choice. exact (conj Exec Post).
Qed.

Theorem terminates_execution tick Q s :
  Terminates tick Q s ->
  exists bound, forall bits, exists steps t rest,
    steps <= bound /\ drive tick steps s bits = Some (t,rest) /\ Q t.
Proof.
  intro Run. destruct (terminates_bounded tick Q s Run) as [bound WithinBound].
  exists bound. exact (within_execution tick Q bound s WithinBound).
Qed.

Corollary terminates_nonempty tick Q s :
  Terminates tick Q s -> exists t, Q t.
Proof.
  intro Run. destruct (terminates_execution tick Q s Run) as [bound Every].
  destruct (Every (fun _ => false)) as [steps [t [rest [_ [_ Post]]]]].
  exists t. exact Post.
Qed.

Lemma eventually_terminates e Q s :
  Eventually e Q s -> Terminates (execute e) Q s.
Proof.
  intro Run. induction Run as [s Stop|s P Step Next IH].
  - apply stops. exact Stop.
  - exact (advances (execute e) Q s P Step IH).
Qed.

End X64ExecutionBound.
Print Assumptions X64ExecutionBound.terminates_bounded.
Print Assumptions X64ExecutionBound.choose_spec.
Print Assumptions X64ExecutionBound.terminates_execution.
Print Assumptions X64ExecutionBound.terminates_nonempty.
