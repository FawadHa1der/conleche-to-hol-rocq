(** The base and high-axis evaluations suffice for every cut, escape,
    and universal level equivalence. Each high point raises just one
    positive argument of a bit vector. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import LevelAxis.

Definition height u v := S (S (Nat.max (depth u) (depth v))).
Definition ray U ys h (p:list nat -> Prop) :=
  exists i, i < U /\ 0 < atn ys i /\ p (set_at i h ys).
Definition growing U ys u v :=
  ray U ys (height u v) (fun zs =>
    height u v <= vlevel_eval zs v /\ vlevel_eval zs u < vlevel_eval zs v).
Definition free U ys u v :=
  ray U ys (height u v) (fun zs =>
    vlevel_eval zs u < height u v /\ height u v <= vlevel_eval zs v).

Section Row.
Context {U:nat} {u v:VLevel} (wu:vlevel_wf U u) (wv:vlevel_wf U v).
Local Abbreviation H := (height u v).
Local Abbreviation val := vlevel_eval.

Lemma limits : S (depth u) < H /\ S (depth v) < H.
Proof. unfold height;lia. Qed.

Lemma forward xs ys : bits U ys -> mask U xs ys -> val xs u < val xs v ->
  val ys v < val xs v -> growing U ys u v.
Proof.
  intros small same diff moves. destruct limits as [hu hv].
  destruct (winner xs wv) as [[_ stable]|(i & t & k & nz & bound & eq & low)].
  - specialize (stable _ same). lia.
  - assert (pos : 0 < atn ys i) by (specialize (same i k);lia).
    exists i. split;[exact k|]. split;[exact pos|].
    pose proof (@axes U i H ys pos ltac:(lia)) as m.
    specialize (low _ (chain same m)). rewrite look,Nat.eqb_refl in low by assumption.
    pose proof (minimum small same wu) as a.
    pose proof (@project U u wu ys i pos H xs ltac:(lia) (reverse same)) as b. lia.
Qed.

Lemma cross ys b : bits U ys ->
  ((exists xs, mask U xs ys /\ leap u v b xs) <->
   val ys u <= b /\ (b < val ys v \/ growing U ys u v)).
Proof.
  intros small. destruct limits as [hu hv]. split.
  - intros (xs & same & a & c). destruct (minimum small same wu).
    split;[lia|]. destruct (Nat.lt_ge_cases b (val ys v));[now left|].
    right. exact (forward small same ltac:(lia) ltac:(lia)).
  - intros [a [c|(i & k & pos & large & diff)]].
    + exists ys. split;[intros j _;reflexivity|exact (conj a c)].
    + assert (self : mask U ys ys) by (intros j _;reflexivity).
      pose proof (minimum small self wv) as minv.
      destruct (@along U v wv ys i pos H ltac:(lia)) as [bad|(t & _ & eq & low)];[lia|].
      destruct (Nat.lt_ge_cases b (val ys v)) as [gt|below].
      * exists ys. split;[exact self|]. unfold leap;lia.
      * pose proof (low ys self) as low0.
        set (h := S b - t). assert (enough : 0 < h) by (unfold h;lia).
        pose proof (@axes U i h ys pos enough) as m.
        exists (set_at i h ys). split;[exact (reverse m)|].
        specialize (low _ m). rewrite look,Nat.eqb_refl in low by assumption.
        pose proof (@project U u wu ys i pos h _ enough (@axes U i H ys pos ltac:(lia))) as p.
        rewrite look,Nat.eqb_refl in p by assumption. unfold leap,h in *. lia.
Qed.

Lemma escape ys : bits U ys ->
  ((exists xs, mask U xs ys /\ gap u v xs) <-> free U ys u v).
Proof.
  intro small. destruct limits as [hu hv].
  assert (self : mask U ys ys) by (intros j _;reflexivity).
  split.
  - intros (xs & same & diff). unfold gap in diff.
    destruct (winner xs wv) as [[_cap _]|(i & t & k & nz & bound & eq & low)];[lia|].
    assert (pos : 0 < atn ys i) by (specialize (same i k);lia).
    exists i. split;[exact k|]. split;[exact pos|].
    specialize (low _ (chain same (@axes U i H ys pos ltac:(lia)))).
    rewrite look,Nat.eqb_refl in low by assumption.
    pose proof (minimum small same wu) as a.
    pose proof (@project U u wu ys i pos H xs ltac:(lia) (reverse same)) as p. lia.
  - intros (i & k & pos & below & above).
    pose proof (minimum small self wv) as minv.
    destruct (@along U v wv ys i pos H ltac:(lia)) as [bad|(t & _ & eq & low)];[lia|].
    set (h := H + depth v). assert (enough : 0 < h) by (unfold h;lia).
    pose proof (@axes U i h ys pos enough) as m.
    exists (set_at i h ys). split;[exact (reverse m)|].
    specialize (low _ m). rewrite look,Nat.eqb_refl in low by assumption.
    pose proof (minimum small self wu) as minu.
    destruct (@along U u wu ys i pos h enough) as [cap|(s & _ & hit & lower)].
    + unfold gap,h in *. lia.
    + specialize (lower _ (@axes U i H ys pos ltac:(lia))).
      rewrite look,Nat.eqb_refl in lower by assumption. lia.
Qed.
End Row.

Print Assumptions limits.
Print Assumptions forward.
Print Assumptions cross.
Print Assumptions escape.
