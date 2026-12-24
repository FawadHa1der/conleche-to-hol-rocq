(** Two parameters, no successor. Full rank answers make adaptive
    testing strictly cheaper than a predetermined evaluation list. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel RayMinimum TwinRay TwinRayOracle.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition A := [2;0].
Definition B := [0;2].
Definition C := [2;1].
Definition D := [1;2].

Definition invariant e :=
  val C e <= 2 /\ val D e <= 2 /\ (val B e = 0 \/ val B e = 2) /\
  (val A e = 0 -> val D e = val B e) /\
  (val A e <> 0 -> val C e = 2).

Lemma corner e : bounded 2 0 e -> invariant e.
Proof.
  unfold bounded,invariant. induction e as [|e ih|e ih v jh|e ih v jh|i];
    cbn [vlevel_wf depth]; intros [wf cap].
  - cbn;lia.
  - lia.
  - destruct wf as [a b]. apply Nat.max_lub_iff in cap as [c d].
    destruct (ih (conj a c)) as (ce & de & be & ze & pe).
    destruct (jh (conj b d)) as (cv & dv & bv & zv & pv).
    cbn [vlevel_eval]. repeat split.
    + now apply Nat.max_lub.
    + now apply Nat.max_lub.
    + clear -be bv. lia.
    + clear -ze zv. lia.
    + clear -pe pv ce cv. lia.
  - destruct wf as [a b]. apply Nat.max_lub_iff in cap as [c d].
    destruct (ih (conj a c)) as (ce & de & be & ze & pe).
    destruct (jh (conj b d)) as (cv & dv & bv & zv & pv).
    cbn [vlevel_eval]. unfold vlevel_imax_nat. repeat split.
    + clear -ce cv. destruct (val C v);lia.
    + clear -de dv. destruct (val D v);lia.
    + clear -be bv. destruct bv as [->| ->];[now left|]. right. destruct be;lia.
    + clear -zv bv de be. destruct (val A v) eqn:m;[|lia].
      rewrite (zv eq_refl). destruct bv as [->| ->];[reflexivity|lia].
    + clear -pv ce. destruct (val A v);[lia|]. rewrite pv by lia. lia.
  - destruct i as [|[|i]];try lia;cbn;lia.
Qed.

Definition third x := if x =? 0 then C else D.

Lemma discriminate_levels u v : bounded 2 0 u -> bounded 2 0 v ->
  val A u = val A v -> val B u = val B v ->
  val (third (val A u)) u = val (third (val A u)) v ->
  vlevel_equiv u v.
Proof.
  intros hu hv a b t.
  destruct (corner hu) as (_ & _ & _ & zu & pu).
  destruct (corner hv) as (_ & _ & _ & zv & pv).
  apply (proj1 (RayMinimum.correct (proj1 hu) (proj1 hv) (proj2 hu) (proj2 hv))).
  unfold decide. apply forallb_forall.
  change (forall xs, In xs [B;A;C;D] -> (val xs u =? val xs v) = true).
  unfold third in t. intros xs member. apply Nat.eqb_eq.
  destruct member as [<-|[<-|[<-|[<-|[]]]]];try assumption.
  - destruct (Nat.eqb_spec (val A u) 0);[assumption|rewrite pu,pv by congruence;reflexivity].
  - destruct (Nat.eqb_spec (val A u) 0);[rewrite zu,zv by congruence;assumption|assumption].
Qed.

Definition answers := (nat*nat*nat)%type.
Definition query := list nat.
Definition oracle := query -> answers.

Definition three (ask:oracle) :=
  let '(x,y,z) as a := ask A in
  test true true a && test true true (ask B) && test true true (ask (third x)).

Theorem correct i v j w : bounded 2 0 v -> bounded 2 0 j -> bounded 2 0 w ->
  (three (row v j w) = true <-> target i i v j w).
Proof.
  intros a b c. unfold three,row,test,target.
  rewrite !andb_true_iff,!Nat.eqb_eq.
  split.
  - intro h. split;[apply (discriminate_levels a b);tauto|].
    split;[apply (discriminate_levels a c);tauto|auto].
  - intros [l [r _]]. rewrite <- !l,<- !r. tauto.
Qed.

Print Assumptions corner.
Print Assumptions discriminate_levels.
Print Assumptions correct.
