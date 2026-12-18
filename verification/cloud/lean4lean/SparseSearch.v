(** A second, executable decision procedure. Enumerate supports, allowing
    one exceptional value, and evaluate the original trees directly.
    This recursion does not construct a list of all assignments or atoms. *)
From Stdlib Require Import List Bool Arith PeanoNat Lia.
From LeanPort Require Import LevelSat.
From ConLeche Require Import Syntax.
From Joint Require Import UniverseBridge AtomComplete LevelDecision EveryName BinderProbe BinaryGrowth.
Import ListNotations.
Unset Implicit Arguments.

Definition update (rho : LP.name -> nat) x k y :=
  if LP.name_eqb x y then k else rho y.

Fixpoint search (M : nat) (p : (LP.name -> nat) -> bool) (xs : list LP.name)
    (free : bool) (rho : LP.name -> nat) : bool :=
  match xs with
  | [] => p rho
  | x :: rest =>
      search M p rest free (update rho x 0) &&
      search M p rest free (update rho x 1) &&
      (if free then search M p rest false (update rho x (M + 2)) else true)
  end.

Lemma search_all M p xs :
  (forall rho, p rho = true) -> forall free rho, search M p xs free rho = true.
Proof.
  intro h. induction xs as [|x xs ih]; intros free rho.
  - apply h.
  - destruct free; cbn [search]; now rewrite !ih.
Qed.

Lemma exhaustive M p xs target :
  forall domain, (forall (f g : LP.name -> nat), (forall x, In x domain -> f x = g x) -> p f = p g) ->
  NoDup xs -> sparse M target ->
  forall free rho,
  (forall y, In y xs -> 1 < target y -> free = true) ->
  (forall y, In y domain -> ~ In y xs -> rho y = target y) ->
  search M p xs free rho = true -> p target = true.
Proof.
  intros domain ext nd [range unique]. induction nd as [|x xs fresh nd ih];
    intros free rho allow fixed hit.
  - cbn [search] in hit. rewrite <- (ext rho target); [exact hit|].
    intros y i. apply fixed; [exact i|auto].
  - cbn [search] in hit. rewrite !andb_true_iff in hit.
    destruct hit as [[zero one] high].
    assert (same : forall y, In y domain -> ~ In y xs -> update rho x (target x) y = target y).
    { intros y member out. unfold update. destruct (LP.name_eqb x y) eqn:e.
      - apply LP.name_eqb_eq in e. now subst.
      - apply fixed; [exact member|]. intros [equal|inside]; [subst; rewrite LP.name_eqb_refl in e; discriminate|auto]. }
    assert (tail : forall y, In y xs -> 1 < target y -> free = true).
    { intros. apply (allow y); [now right|assumption]. }
    destruct (range x) as [h|[h|h]].
    + eapply (ih free _ tail same). now rewrite h.
    + eapply (ih free _ tail same). now rewrite h.
    + assert (open : free = true) by (apply (allow x); [now left|lia]).
      subst free. refine (ih false _ _ same _); [|now rewrite h].
      intros y inside large. exfalso. apply fresh.
      rewrite (unique x y ltac:(lia) large). assumption.
Qed.

Lemma on_support u (f g : LP.name -> nat) :
  (forall x, In x (params_of u) -> f x = g x) ->
  Level_eval (fun n => f (encode n)) u = Level_eval (fun n => g (encode n)) u.
Proof.
  induction u; cbn [params_of Level_eval]; intro h; try reflexivity.
  - now rewrite IHu.
  - rewrite IHu1, IHu2; [reflexivity| |]; intros; apply h; apply in_or_app; auto.
  - rewrite IHu1, IHu2; [reflexivity| |]; intros; apply h; apply in_or_app; auto.
  - apply h. now left.
Qed.

Definition compare_at u v (rho : LP.name -> nat) :=
  Nat.eqb (Level_eval (fun n => rho (encode n)) u) (Level_eval (fun n => rho (encode n)) v).
Definition sparse_eq u v :=
  search (depth u v) (compare_at u v) (probe_params u v) true (fun _ => 0).

Theorem sparse_eq_exact u v : LP.Accept (sparse_eq u v) = decide u v.
Proof.
  destruct (decision_total u v) as [[|] answer].
  - rewrite answer. f_equal. apply search_all. intro rho.
    apply Nat.eqb_eq. exact (proj1 (decision_exact u v) answer _).
  - rewrite answer. f_equal. destruct (sparse_eq u v) eqn:check; [|reflexivity].
    exfalso. apply (decision_negative _ _ answer).
    destruct (negative_witness _ _ _ (depth u v) answer (Nat.le_refl _)) as [a [ha diff]].
    set (r := AtomComplete.probe a (depth u v)) in *.
    assert (ok : compare_at u v r = true).
    { refine (exhaustive (depth u v) (compare_at u v) (probe_params u v) r (probe_params u v)
        _ (probe_params_unique _ _) (probe_sparse a _) true (fun _ => 0) _ _ check).
      - intros f g same. unfold compare_at. f_equal; apply on_support; intros x hx; apply same;
          unfold probe_params; apply nodup_In; apply in_or_app; auto.
      - auto.
      - tauto. }
    unfold compare_at in ok. apply Nat.eqb_eq in ok. unfold witness. rewrite ha. exact ok.
Qed.

(** Full binary/ternary recursion tree, before Boolean short-circuiting. *)
Fixpoint leaves (k : nat) (free : bool) : nat :=
  match k with
  | 0 => 1
  | S j => 2 * leaves j free + if free then leaves j false else 0
  end.

Theorem leaf_count k :
  leaves k false = 2 ^ k /\ 2 * leaves k true = (k + 2) * 2 ^ k.
Proof.
  induction k as [|k [a b]]; [split; reflexivity|].
  cbn [leaves Nat.pow]. split; nia.
Qed.

(** At m=30 the normalizer's list has over three billion entries.
    The alternative evaluates only the two original expression trees
    per leaf, with at most eight leaves because there are two names. *)
Example thirty_clauses :
  let u := con (small 1) in let v := con (big (copies 30)) in
  leaves (length (probe_params u v)) true = 8 /\ sparse_eq u v = false.
Proof. vm_compute. split; reflexivity. Qed.

Print Assumptions exhaustive.
Print Assumptions sparse_eq_exact.
Print Assumptions leaf_count.
Print Assumptions thirty_clauses.
