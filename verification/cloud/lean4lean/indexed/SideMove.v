(** Both packing tests depend only on equalities between replies to
    one query. First discard all coordinates outside the scope,
    then transport the tests to a row of small consecutive gaps. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel SideFamily SidePack SideWeight SideGrid.
From Joint Require SideTransfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.

Definition row (x:list nat) := [nth 0 x 0;nth 1 x 0;nth 2 x 0;nth 3 x 0].
Definition small u := vlevel_wf 4 u /\ depth u<=6.

Lemma members b p : In p (pairs b) -> small (fst p) /\ small (snd p).
Proof.
  intro mem. pose proof (classify b) as good.
  apply Forall_forall with (x:=p) in good;[|exact mem]. unfold small. tauto.
Qed.

Lemma transport b x y :
  (forall u v,small u -> small v -> (val x u=?val x v)=(val y u=?val y v)) ->
  cuts b x=cuts b y /\ lost b x=lost b y.
Proof.
  intro eq.
  assert (ref:small (base b)).
  { exact (proj2 (@members b (yes b 0,no b 0) ltac:(now left))). }
  unfold cuts,lost,losses. split;f_equal;apply filter_ext_in;
    intros p mem;destruct (@members b p mem) as [l r].
  - unfold separates. now rewrite (eq _ _ l r).
  - unfold evicts. now rewrite (eq _ _ l ref),(eq _ _ r ref).
Qed.

Theorem reduce x b :
  cuts b x=cuts b (row x) /\ lost b x=lost b (row x).
Proof.
  apply transport.
  assert (eq:forall u,vlevel_wf 4 u -> val x u=val (row x) u).
  { apply same_eval. intros [|[|[|[|i]]]] lt;try reflexivity;lia. }
  intros u v [wu _] [wv _]. now rewrite (eq u wu),(eq v wv).
Qed.

Theorem move x f b : SideTransfer.preserves x f ->
  cuts b x=cuts b (map f x) /\ lost b x=lost b (map f x).
Proof.
  intro good. apply transport. intros u v [_ du] [_ dv].
  apply eq_true_iff_eq. rewrite !Nat.eqb_eq.
  symmetry. exact (@SideTransfer.compare x f good u v du dv).
Qed.

Theorem ok_move m y z t f : SideTransfer.preserves [m;y;z;t] f ->
  (m=0 \/ y=0 /\ z=0 /\ Nat.max 6 (m+2)<t) -> ok (map f [m;y;z;t])=true.
Proof.
  intros good early. unfold ok. cbn [map nth].
  rewrite orb_true_iff,!andb_true_iff,!Nat.eqb_eq,Nat.ltb_lt.
  pose proof (@SideTransfer.allowed m y z t f good early). tauto.
Qed.

Print Assumptions members.
Print Assumptions transport.
Print Assumptions reduce.
Print Assumptions move.
Print Assumptions ok_move.
