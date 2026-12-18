(** Two properties of atoms emitted by the original LeanPort normalizer.
    A variable guards itself. Offsets depend on successor depth even when
    the imax rules duplicate arbitrarily large subterms. *)
From Stdlib Require Import List Arith PeanoNat Lia.
From LeanPort Require Import Syntax Universes UniverseSoundness.
From Joint Require Import AtomComplete.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint succ_depth (u : level) : nat :=
  match u with
  | LZero | LParam _ | LMVar _ => 0
  | LSucc v => S (succ_depth v)
  | LMax a b | LIMax a b => Nat.max (succ_depth a) (succ_depth b)
  end.

Lemma succ_depth_nodes u : succ_depth u < level_nodes u.
Proof. induction u; cbn [succ_depth level_nodes]; lia. Qed.

Local Definition bounded_atoms (bound : nat) (xs : list sublevel) :=
  Forall atom_ok xs /\ max_offset xs <= bound.

Local Lemma widen_atoms b c xs :
  bounded_atoms b xs -> b <= c -> bounded_atoms c xs.
Proof.
  intros [H V] le. split; [exact H|exact (Nat.le_trans _ _ _ V le)].
Qed.

Local Lemma offset_append xs ys :
  max_offset (xs ++ ys) = Nat.max (max_offset xs) (max_offset ys).
Proof.
  induction xs as [|x xs IH]; simpl; [reflexivity|].
  rewrite IH, Nat.max_assoc. reflexivity.
Qed.

Local Lemma append_atoms b xs ys :
  bounded_atoms b xs -> bounded_atoms b ys -> bounded_atoms b (xs ++ ys).
Proof.
  intros [Hx Bx] [Hy By]. split.
  - apply Forall_app. now split.
  - rewrite offset_append. now apply Nat.max_lub.
Qed.

Local Lemma const_atoms b p k :
  k <= b -> bounded_atoms b (const_atom p k).
Proof.
  intros H. destruct k.
  - split; [constructor|exact H].
  - split.
    + constructor; [cbn [atom_ok]; lia|constructor].
    + cbn [const_atom max_offset offset]. lia.
Qed.

Local Lemma variable_atoms b p n k xs :
  k <= b -> bounded_atoms b xs ->
  bounded_atoms b (SubVar (guard_insert n p) n k :: xs).
Proof.
  intros H [Hx Bx]. split.
  - constructor; [|exact Hx]. cbn [atom_ok]. unfold guard_insert.
    destruct (name_mem n p) eqn:E; [exact E|].
    apply name_mem_spec. now left.
  - cbn [max_offset offset]. now apply Nat.max_lub.
Qed.

Local Lemma combine_atoms b a c xs :
  (forall us, a = Accept us -> bounded_atoms b us) ->
  (forall vs, c = Accept vs -> bounded_atoms b vs) ->
  combine_levels a c = Accept xs -> bounded_atoms b xs.
Proof.
  intros left_ok right_ok. destruct a as [us|e|d]; try discriminate.
  destruct c as [vs|e|d]; try discriminate.
  intro H. inversion H; subst. apply append_atoms.
  - apply left_ok. reflexivity.
  - apply right_ok. reflexivity.
Qed.

Local Lemma aux_atoms fuel u p k xs :
  normalize_aux fuel u p k = Accept xs ->
  bounded_atoms (k + succ_depth u) xs.
Proof.
  revert u p k xs. induction fuel as [|fuel IH]; intros u p k xs H; [discriminate|].
  destruct u as [|u|u v|u v|n|n].
  - inversion H; subst. apply const_atoms. lia.
  - cbn [normalize_aux] in H.
    eapply widen_atoms; [exact (IH _ _ _ _ H)|cbn [succ_depth]; lia].
  - cbn [normalize_aux] in H.
    eapply combine_atoms; [| |exact H];
      (intros ys E; eapply widen_atoms; [exact (IH _ _ _ _ E)|cbn [succ_depth]; lia]).
  - destruct v as [|v|v w|v w|n|n]; cbn [normalize_aux] in H.
    + inversion H; subst. apply const_atoms. lia.
    + eapply combine_atoms; [| |exact H];
        (intros ys E; eapply widen_atoms; [exact (IH _ _ _ _ E)|cbn [succ_depth]; lia]).
    + eapply combine_atoms; [| |exact H];
        (intros ys E; eapply widen_atoms; [exact (IH _ _ _ _ E)|cbn [succ_depth]; lia]).
    + eapply combine_atoms; [| |exact H];
        (intros ys E; eapply widen_atoms; [exact (IH _ _ _ _ E)|cbn [succ_depth]; lia]).
    + destruct (normalize_aux fuel u (guard_insert n p) k) as [ys|e|d] eqn:E;
        try discriminate.
      inversion H; subst. apply append_atoms; [apply const_atoms; lia|].
      apply variable_atoms; [lia|].
      eapply widen_atoms; [exact (IH _ _ _ _ E)|cbn [succ_depth]; lia].
    + discriminate.
  - inversion H; subst. apply append_atoms; [apply const_atoms; lia|].
    apply variable_atoms; [lia|]. split; [constructor|apply Nat.le_0_l].
  - discriminate.
Qed.

Theorem normalize_level_depth fuel u xs :
  normalize_level fuel u = Accept xs ->
  Forall atom_ok xs /\ max_offset xs <= succ_depth u.
Proof.
  unfold normalize_level. destruct (level_has_meta u); [discriminate|].
  intro H. exact (aux_atoms fuel u [] 0 xs H).
Qed.

Theorem normalize_level_invariant fuel u xs :
  normalize_level fuel u = Accept xs ->
  Forall atom_ok xs /\ max_offset xs < level_nodes u.
Proof.
  intro H. destruct (normalize_level_depth fuel u xs H) as [A B].
  split; [exact A|]. exact (Nat.le_lt_trans _ _ _ B (succ_depth_nodes u)).
Qed.

Print Assumptions normalize_level_depth.
Print Assumptions normalize_level_invariant.
