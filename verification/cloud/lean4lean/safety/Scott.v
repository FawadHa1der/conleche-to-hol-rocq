(** The diagonal halting predicate on raw de Bruijn syntax.
    A code is supplied as data. There is no assumed lambda-level
    operation taking an arbitrary running program to its code. *)
From Stdlib Require Import Arith Lia.
From LeanPort Require Import PatternConfluence.
From Joint Require Import Arrows Reduction WeakHead Observe.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation term := (tm unit).
Local Abbreviation closed := (@Arrows.scoped unit 0).
Local Abbreviation path := (VRTClosure wh_step).

(** Scott naturals have zero and successor handlers. The three term
    handlers receive an index, an encoded body, or two encoded children.
    An index is data even if it is out of scope in the quoted program. *)
Fixpoint number n : term :=
  match n with
  | 0 => lam tt (lam tt (var 1))
  | S k => lam tt (lam tt (app (var 0) (number k)))
  end.

Fixpoint code (p:term) : term :=
  lam tt (lam tt (lam tt
    (match p with
    | var i => app (var 2) (number i)
    | lam _ b => app (var 1) (code b)
    | app f x => app (app (var 0) (code f)) (code x)
    end))).

Lemma number_scoped n : forall k, scoped k (number n).
Proof. induction n; intro k; cbn; [lia|split; [lia|apply IHn]]. Qed.

Lemma code_scoped p : forall k, scoped k (code p).
Proof.
  induction p; intro k; cbn; repeat split; try lia; auto using number_scoped.
Qed.

Theorem code_closed p : closed (code p).
Proof. apply code_scoped. Qed.

Lemma number_inj i j : number i = number j -> i = j.
Proof.
  revert j. induction i; intros [|j] H; cbn in H; try discriminate; auto.
  f_equal. apply IHi. now injection H.
Qed.

Theorem code_inj p q : code p = code q -> p = q.
Proof.
  revert q. induction p as [i|[] b ih|f leftIH x rightIH];
    intros [j|[] c|g y] H; cbn in H; try discriminate;
    injection H; intros; f_equal; auto using number_inj.
Qed.

(** Observable behavior of the Scott constructors, with arbitrary
    closed handlers. Every equation uses only raw weak-head steps. *)
Definition test (d q a b:term) := app (app (app d q) a) b.
Definition branch (p:term) (v l a:term) :=
  match p with
  | var i => app v (number i)
  | lam _ b => app l (code b)
  | app f x => app (app a (code f)) (code x)
  end.

Lemma closed_sub (t:term) : (forall k, scoped k t) -> forall n x, sub n x t = t.
Proof. intros h n x. exact (@CBN.sub_closed _ n _ (h n)). Qed.

Lemma number_case n z s : closed z -> closed s ->
  path (app (app (number n) z) s)
    (match n with 0 => z | S k => app s (number k) end).
Proof.
  intros hz hs. destruct n as [|k];
    refine (VRTC_head (wh_app s (wh_beta _ z)) _);
    refine (VRTC_head (wh_beta _ s) _); cbn [sub Nat.eqb Nat.ltb].
  - rewrite (@CBN.lift_closed _ _ hz), (@CBN.sub_closed _ _ s hz). exact VRTC_rfl.
  - rewrite !(@closed_sub _ (number_scoped k)). exact VRTC_rfl.
Qed.

Lemma code_case p v l a : closed v -> closed l -> closed a ->
  path (test (code p) v l a) (branch p v l a).
Proof.
  intros hv hl ha. destruct p as [i|[] b|f x];
    refine (VRTC_head (wh_app a (wh_app l (wh_beta _ v))) _);
    refine (VRTC_head (wh_app a (wh_beta _ l)) _);
    refine (VRTC_head (wh_beta _ a) _);
    cbn [sub Nat.eqb Nat.ltb];
    repeat rewrite (@CBN.lift_closed _ _ hv);
    repeat rewrite (@CBN.lift_closed _ _ hl);
    repeat rewrite (@closed_sub _ (code_scoped _));
    repeat rewrite (@closed_sub _ (number_scoped _)).
  - rewrite (@CBN.sub_closed _ 1 _ (@CBN.weaken _ _ hv)), (@CBN.sub_closed _ 0 _ hv).
    exact VRTC_rfl.
  - rewrite (@CBN.sub_closed _ 0 _ hl). exact VRTC_rfl.
  - exact VRTC_rfl.
Qed.

(** This is a contract on a lambda term. Its result need only behave
    like the chosen branch for termination, with no boolean normal
    form required. *)
Definition answers (quote:term -> term) (P:term -> Prop) (d:term) :=
  forall p, closed p -> forall a b, closed a -> closed b ->
    (P p -> (wh_halts (test d (quote p) a b) <-> wh_halts a)) /\
    (~ P p -> (wh_halts (test d (quote p) a b) <-> wh_halts b)).

Definition diagonal (quote:term -> term) (p:term) := wh_halts (app p (quote p)).
Definition K p := diagonal code p.

Lemma wh_iff t u : wh_step t u -> (wh_halts t <-> wh_halts u).
Proof.
  intro h. split; intros [v [r n]]; exists v; split; try assumption.
  - apply VRTC_to_hd in r. inversion r as [|x y z s p]; subst.
    + exact (False_rect _ (n u h)).
    + rewrite (CBN.determ h s). now apply VRTC_of_hd.
  - exact (VRTC_head h r).
Qed.

Lemma omega_never : ~ wh_halts omega.
Proof.
  intros [z [p n]]. assert (self : wh_step omega omega) by exact (wh_beta _ dup).
  assert (eq : z = omega).
  { clear n. induction p as [|t u _ ih h]; [reflexivity|].
    subst t. exact (CBN.determ h self). }
  subst z. exact (n _ self).
Qed.

Lemma identity_halts : wh_halts identity.
Proof. exists identity. split; [exact VRTC_rfl|intros y h; inversion h]. Qed.

Definition challenge (d:term) := lam tt (test d (var 0) omega identity).

Lemma challenge_closed d : closed d -> closed (challenge d).
Proof. intro hd. split; [split; [split; [now apply CBN.weaken|apply le_n]|cbn; lia]|cbn; lia]. Qed.

Theorem challenge_law d : closed d ->
  forall q, wh_halts (app (challenge d) q) <-> wh_halts (test d q omega identity).
Proof.
  intros hd q. unfold challenge. rewrite (wh_iff (wh_beta _ q)).
  unfold test. cbn [sub Nat.eqb]. rewrite (@CBN.sub_closed _ _ q hd). reflexivity.
Qed.

(** Neither the syntax of quotation nor its injectivity is used in
    the contradiction. In fact just one fixed branch pair suffices. *)
Definition reverse_test (quote:term -> term) (P:term -> Prop) (d:term) :=
  forall p, closed p ->
    (P p -> ~ wh_halts (test d (quote p) omega identity)) /\
    (~ P p -> wh_halts (test d (quote p) omega identity)).

Theorem no_reverse quote d : closed d -> ~ reverse_test quote (diagonal quote) d.
Proof.
  intros hd h. destruct (h (challenge d) (challenge_closed hd)) as [yes no].
  unfold diagonal in yes, no. rewrite (challenge_law hd) in yes, no.
  assert (reject : ~ wh_halts (test d (quote (challenge d)) omega identity))
    by (intro x; exact (yes x x)).
  exact (reject (no reject)).
Qed.

Lemma answers_reverse quote P d : answers quote P d -> reverse_test quote P d.
Proof.
  intros h p hp.
  destruct (h p hp omega identity ltac:(cbn; lia) ltac:(cbn; lia)) as [yes no].
  split; [intros k t; exact (omega_never (proj1 (yes k) t))|].
  intro k. exact (proj2 (no k) identity_halts).
Qed.

Theorem no_decider d : closed d -> ~ answers code K d.
Proof. intros hd h. exact (@no_reverse code d hd (answers_reverse h)). Qed.

Theorem no_extensional_decider {P:term -> Prop} :
  (forall p, closed p -> (P p <-> K p)) ->
  forall d, closed d -> ~ answers code P d.
Proof.
  intros eq d hd h. apply (no_decider hd). intros p hp a b ha hb.
  now rewrite <- (eq p hp); apply h.
Qed.

Print Assumptions code_closed.
Print Assumptions code_inj.
Print Assumptions number_case.
Print Assumptions code_case.
Print Assumptions challenge_law.
Print Assumptions no_reverse.
Print Assumptions no_decider.
Print Assumptions no_extensional_decider.
