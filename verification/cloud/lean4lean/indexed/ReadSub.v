(** Capture-avoiding substitution under the executable reader.
    The substituted argument is allowed to mention the surrounding
    context. Only the intervening binders need to be crossed. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import CallReader.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma read_lift ps n e : forall d c E,
  read ps d e = Some E ->
  read ps (n+d) (Syntax.lift n c e) = Some (vliftN n c E).
Proof.
  induction e; intros d c E h; cbn [read Syntax.lift] in *; try discriminate.
  { destruct (Nat.ltb_spec n0 d); [|discriminate]. injection h as <-.
    cbn [read vliftN]. unfold vliftVar. rewrite (Nat.ltb_antisym c n0).
    destruct (Nat.leb_spec c n0).
    + rewrite (proj2 (Nat.ltb_lt (n+n0) (n+d)) ltac:(lia)). reflexivity.
    + rewrite (proj2 (Nat.ltb_lt n0 (n+d)) ltac:(lia)). reflexivity.
  }
  { destruct (vlevel_of_level ps l); inversion h. reflexivity. }
  { destruct (arguments ps l); inversion h. reflexivity. }
  { destruct (read ps d e1) as [a|] eqn:p, (read ps d e2) as [v|] eqn:q; try discriminate.
    injection h as <-. rewrite (IHe1 _ c _ p), (IHe2 _ c _ q). reflexivity. }
  all: destruct (read ps d e1) as [a|] eqn:p, (read ps (S d) e2) as [v|] eqn:q;
    try discriminate; injection h as <-;
    rewrite (IHe1 _ c _ p), <- Nat.add_succ_r, (IHe2 _ (S c) _ q); reflexivity.
Qed.

Lemma read_subst ps d x X : read ps d x = Some X ->
  forall e i E, read ps (i+S d) e = Some E ->
    read ps (i+d) (Syntax.subst i x e) = Some (vinst E X i).
Proof.
  intro arg. induction e; intros i E h; cbn [read Syntax.subst] in *; try discriminate.
  { destruct (Nat.ltb_spec n (i+S d)); [|discriminate].
    injection h as <-. cbn [vinst]. unfold vinstVar.
    destruct (Nat.eqb_spec n i).
    + subst n. rewrite Nat.ltb_irrefl.
      destruct i as [|i]; [now rewrite vliftN_zero|apply read_lift; exact arg].
    + destruct (Nat.ltb_spec n i), (Nat.ltb_spec i n); try lia;
        cbn [read].
      * rewrite (proj2 (Nat.ltb_lt n (i+d)) ltac:(lia)). reflexivity.
      * rewrite (proj2 (Nat.ltb_lt (pred n) (i+d)) ltac:(lia)). reflexivity.
  }
  { destruct (vlevel_of_level ps l); inversion h. reflexivity. }
  { destruct (arguments ps l); inversion h. reflexivity. }
  { destruct (read ps (i+S d) e1) as [a|] eqn:p, (read ps (i+S d) e2) as [v|] eqn:q;
      try discriminate.
    injection h as <-. rewrite (IHe1 _ _ p), (IHe2 _ _ q). reflexivity. }
  all: destruct (read ps (i+S d) e1) as [a|] eqn:p, (read ps (S (i+S d)) e2) as [v|] eqn:q;
    try discriminate; injection h as <-;
    change (read ps (S i+S d) e2 = Some v) in q;
    pose proof (IHe2 (S i) _ q) as under; cbn [Nat.add] in under;
    rewrite (IHe1 _ _ p), under; reflexivity.
Qed.

Theorem read_instantiate ps d e E x X :
  read ps (S d) e = Some E -> read ps d x = Some X ->
  read ps d (instantiate e x) = Some (vinst0 E X).
Proof. intros body arg. exact (@read_subst ps d x X arg e 0 E body). Qed.

Print Assumptions read_lift.
Print Assumptions read_subst.
Print Assumptions read_instantiate.
