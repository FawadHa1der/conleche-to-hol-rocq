(** A constructive set-level analysis of the independent table experiment.
    This file mentions no LeanPort judgments. A partial recursor is given
    evidence of reachability in Prop. To compute with a field, it must
    recover that field from the index, without inspecting the evidence. *)
From Stdlib Require Import List Bool.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Model.
Context {Field Index:Type} (f:Field -> Index).

Definition seen i := exists x, f x = i.
Definition recoverable := forall x y, f x = f y -> x = y.
Definition onto := forall i, seen i.

(** Constructive search is a hypothesis for arbitrary sets. *)
Definition search := forall i, {x | f x = i} + {~ seen i}.

Lemma finite_search (dec : forall i j:Index, {i=j}+{i<>j})
    (xs:list Field) (complete:forall x, In x xs) : search.
Proof.
  intro i.
  assert (go : forall ys:list Field,
      {x | f x = i} + {forall x, In x ys -> f x <> i}).
  { induction ys as [|y ys ih].
    - right. intros x contra. contradiction.
    - destruct (dec (f y) i) as [hit|miss].
      + left. now exists y.
      + destruct ih as [found|none]; [now left|right].
        intros x [<-|mem]; [exact miss|exact (none _ mem)]. }
  destruct (go xs) as [found|none]; [now left|right].
  intros [x eq]. exact (none x (complete x) eq).
Qed.

Section Values.
Context {V:Type} (b:Field -> V) (allowed:Index -> V -> Prop).

Definition legal := forall x, allowed (f x) (b x).
Definition compatible := forall x y, f x = f y -> b x = b y.
Definition observed := exists r : forall i, seen i -> V,
  (forall i h, allowed i (r i h)) /\
  (forall x h, r (f x) h = b x).
Definition total := exists r : Index -> V,
  (forall i, allowed i (r i)) /\ (forall x, r (f x) = b x).

Lemma observed_exact (find:search) : observed <-> legal /\ compatible.
Proof.
  split.
  - intros [r [ok compute]]. split.
    + intro x. rewrite <- (compute x (ex_intro _ x eq_refl)). apply ok.
    + intros x y e. rewrite <- (compute x (ex_intro _ x eq_refl)).
      generalize (ex_intro (fun z => f z = f x) x eq_refl).
      rewrite e. apply compute.
  - intros [ok same].
    unshelve eexists.
    + intros i h. destruct (find i) as [[x _]|absent].
      * exact (b x).
      * exact (False_rect _ (absent h)).
    + split.
      * intros i h. destruct (find i) as [[x e]|absent]; [subst i;apply ok|contradiction].
      * intros x h. destruct (find (f x)) as [[y e]|absent]; [apply same;exact e|contradiction].
Qed.

Lemma total_exact (find:search) : total <->
  observed /\ exists fill:forall i, ~ seen i -> V, forall i h, allowed i (fill i h).
Proof.
  split.
  - intros [r [ok compute]]. split.
    + exists (fun i _ => r i). auto.
    + exists (fun i _ => r i). auto.
  - intros [[r [ok compute]] [fill valid]].
    unshelve eexists.
    + intro i. destruct (find i) as [[x e]|no].
      * exact (r i (ex_intro _ x e)).
      * exact (fill i no).
    + split.
      * intro i. destruct (find i) as [[x e]|no]; [apply ok|apply valid].
      * intro x. destruct (find (f x)) as [[y e]|no]; [apply compute|].
        exfalso. apply no. now exists x.
Qed.
End Values.

Definition all_binary := forall b:Field -> bool, observed b (fun _ _ => True).
Definition all_dependent := forall (b:Field -> bool) (allowed:Index -> bool -> Prop),
  legal b allowed -> total b allowed.

Lemma binary_exact (dec:forall x y:Field, {x=y}+{x<>y}) (find:search) :
  all_binary <-> recoverable.
Proof.
  split.
  - intros all x y e.
    pose (test := fun z => if dec x z then true else false).
    pose proof (proj2 (proj1 (observed_exact test _ find) (all test)) x y e) as eq.
    unfold test in eq. destruct (dec x x), (dec x y); congruence.
  - intros inj b. apply (proj2 (observed_exact _ _ find)).
    split; [intros x;exact I|intros x y e;now rewrite (inj x y e)].
Qed.

Theorem dependent_exact (dec:forall x y:Field, {x=y}+{x<>y}) (find:search) :
  all_dependent <-> recoverable /\ onto.
Proof.
  split.
  - intro all. split.
    + apply (proj1 (binary_exact dec find)). intro b.
      exact (proj1 (proj1 (total_exact b _ find) (all b (fun _ _ => True) (fun x => I)))).
    + destruct (all (fun _ => true) (fun i _ => seen i)
        (fun x => ex_intro _ x eq_refl)) as [r [ok _]]. exact ok.
  - intros [inj surj] b allowed ok. apply (proj2 (total_exact b allowed find)). split.
    + apply (proj2 (observed_exact _ _ find)). split; [exact ok|].
      intros x y e. now rewrite (inj x y e).
    + exists (fun _ _ => true). intros i no. exact (False_rect _ (no (surj i))).
Qed.
End Model.

Print Assumptions finite_search.
Print Assumptions observed_exact.
Print Assumptions total_exact.
Print Assumptions binary_exact.
Print Assumptions dependent_exact.
