(** Universes of graph values. Only a [ty] token consumes a level.
    Arrow tokens reuse the level for every input and the output.
    At the boundary the sole available token is an atom, allowing two
    distinct values, neither of which can have a nonempty decoding.
    Choose the nonempty one for the universe just below the boundary
    to keep that sort distinct from all products. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Export SparseGraph.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive room : nat -> token -> Prop :=
| room_atom i : room i atom
| room_type i t : room i t -> room (S i) (ty t)
| room_arrow i F t :
    (forall f, In f F -> room i f) -> room i t -> room i (arr F t).

Definition U (n i:nat) : Val := fun t =>
  match t with
  | atom => n = S i
  | ty s => (n = i /\ s = atom) \/ (n < i /\ room (i - n) s)
  | _ => False
  end.

Lemma room_lift i t : room i t -> forall j, i <= j -> room j t.
Proof.
  induction 1 as [i|i t h ih|i F t h ih a ia]; intros j big.
  - constructor.
  - destruct j; [lia|constructor; apply ih; lia].
  - constructor; [intros f hf; exact (ih f hf _ big)|now apply ia].
Qed.

Lemma room_u n i t : D (U n i) t -> n <= i /\ room (i - n) t.
Proof.
  intros [[e ->]|[h r]]; split; try lia; [constructor|assumption].
Qed.

Lemma room_value n i A t : El (U n i) A -> D A t ->
    n < i /\ room (i - n - 1) t.
Proof.
  intros [h _] a. destruct (h (ty t) a) as [[_ e]|[le r]]; [discriminate|].
  split; [exact le|]. inversion r as [|m s k eqn|]; subst. eapply room_lift; [exact k|lia].
Qed.

Lemma u_sort n i : El (U n (S i)) (U n i).
Proof.
  split.
  - intros [|s|F z] hs; try contradiction.
    + left. exact (conj hs eq_refl).
    + destruct (@room_u n i s hs) as [le r]. right. split; [lia|].
      replace (S i - n) with (S (i - n)) by lia. now constructor.
  - intros [|s|F z] t h _ l; try contradiction; now inversion l.
Qed.

Lemma u_thin n i A x y : i <= n -> El (U n i) A ->
  El A x -> El A y -> eqv x y.
Proof.
  intros lo h [p _] [q _] t. split; intro e.
  - destruct (room_value h (p _ e)); lia.
  - destruct (room_value h (q _ e)); lia.
Qed.

Lemma u_split n : exists x y, El (U n n) x /\ El (U n n) y /\ ~ eqv x y.
Proof.
  exists (fun _ => False), (D (U n n)). split.
  - split; [intros t h; contradiction|intros s t h; contradiction].
  - split.
    + split; [intros t h; assumption|intros s t p h; exact (fun _ => h)].
    + intro e. exact (proj2 (e atom) (or_introl (conj eq_refl eq_refl))).
Qed.

(** Even for a domain of arbitrarily high rank, every output token
    witnesses a strictly positive codomain level. This is the reason
    [imax] suffices where an unrestricted maximum would be easier. *)
Lemma u_pi n i j A B : El (U n i) A ->
    (forall x, El A x -> El (U n j) (B x)) ->
    El (U n (vlevel_imax_nat i j)) (pi A B).
Proof.
  intros a b. split.
  - intros [|[|s|F t]|G r] h; try contradiction.
    destruct h as [input output].
    destruct (room_value (b _ (C_el A F)) output) as [hi rt].
    destruct j as [|j]; [lia|]. unfold vlevel_imax_nat. right. split; [lia|].
    replace (Nat.max i (S j) - n) with (S (Nat.max i (S j) - n - 1)) by lia. constructor.
    apply room_arrow.
    + intros f hf. destruct (room_value a (input f hf)) as [d rf].
      eapply room_lift; [exact rf|lia].
    + eapply room_lift; [exact rt|lia].
  - intros [|s|F t] z h _ l; try contradiction; now inversion l.
Qed.

Lemma u_marker n i : n <= S i -> exists t, U n i t /\ (forall A B, ~ pi A B t).
Proof.
  intro h. destruct (Nat.eq_dec n (S i)) as [e|ne].
  - exists atom. split; [exact e|intros A B; simpl; tauto].
  - exists (ty atom). split; [|intros A B; simpl; tauto].
    destruct (Nat.eq_dec n i); [left; tauto|right; split; [lia|constructor]].
Qed.

Lemma u_apart n i : n <= S i -> 0 < i -> ~ eqv (U n i) (U n 0).
Proof.
  intros h pos e. destruct (Nat.eq_dec n (S i)) as [a|na].
  - pose proof (proj1 (e atom) a) as bad. cbn in bad. lia.
  - destruct (Nat.eq_dec n 0) as [z|nz].
    + assert (m : U n i (ty (arr [] atom))).
      { right. split; [lia|constructor; [intros f hf; inversion hf|constructor]]. }
      destruct (proj1 (e _) m) as [[_ bad]|[bad _]]; [discriminate|lia].
    + assert (m : U n i (ty atom)).
      { destruct (Nat.eq_dec n i); [left; tauto|right; split; [lia|constructor]]. }
      destruct (proj1 (e _) m) as [[bad _]|[bad _]]; lia.
Qed.

Print Assumptions u_marker.
Print Assumptions u_apart.
Print Assumptions room_lift.
Print Assumptions room_value.
Print Assumptions u_sort.
Print Assumptions u_thin.
Print Assumptions u_split.
Print Assumptions u_pi.
