(** When both outside coordinates are positive the last two
    summands already attain the uniform depth bound. This is
    independent of the orientation and of the edited coordinate. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel SideFamily.
From Joint Require SignalRoute SidePack SideWeight.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.

Definition built b u :=
  exists i a c d r f,u=level b i a c d r f.

Lemma constructed b p : In p (pairs b) -> built b (fst p) /\ built b (snd p).
Proof.
  unfold pairs. intro mem. apply in_map_iff in mem as [i [<- _]].
  cbn [fst snd]. unfold built.
  do 14 (destruct i as [|i];[split;repeat eexists|]).
  split;repeat eexists.
Qed.

Lemma floor xs a c : 0<val xs a -> 0<val xs c ->
  6+Nat.max (Nat.max (val xs a) (val xs T)) (val xs c)<=val xs (tall a c).
Proof.
  intros pos active. unfold tall.
  change (6+Nat.max (Nat.max (val xs a) (val xs T)) (val xs c)<=
    vlevel_imax_nat (vlevel_imax_nat
      (6+Nat.max (Nat.max (val xs a) (val xs T)) (val xs c)) (val xs a)) (val xs c)).
  destruct (val xs a),(val xs c);try lia.
  unfold vlevel_imax_nat. eapply Nat.le_trans;apply Nat.le_max_l.
Qed.

Lemma end_terms b u xs : built b u ->
  Nat.max (val xs (tall (Y b) M)) (val xs (tall (Y b) (Z b)))<=val xs u.
Proof.
  intros (i & a & c & d & r & f & ->). unfold level.
  do 8 (eapply Nat.le_trans;[|apply Nat.le_max_r]). apply le_n.
Qed.

Lemma value b m y z t u : 0<y -> 0<z -> built b u -> vlevel_wf 4 u -> depth u<=6 ->
  val [m;y;z;t] u=6+Nat.max (Nat.max m y) (Nat.max z t).
Proof.
  intros py pz made wf dep. apply Nat.le_antisymm.
  - pose proof (@SignalRoute.upper 4 u [m;y;z;t] (Nat.max (Nat.max m y) (Nat.max z t)) wf
      ltac:(intros [|[|[|[|i]]]] lt;cbn [nth];lia)). lia.
  - eapply Nat.le_trans;[|exact (@end_terms b u [m;y;z;t] made)].
    assert (on:0<val [m;y;z;t] (Y b)) by (destruct b;assumption).
    assert (live:0<val [m;y;z;t] (Z b)) by (destruct b;assumption).
    pose proof (@floor [m;y;z;t] (Y b) (Z b) on live) as side.
    assert (mark:0<m -> 6+Nat.max (Nat.max (val [m;y;z;t] (Y b)) t) m<=
      val [m;y;z;t] (tall (Y b) M)).
    { exact (@floor [m;y;z;t] (Y b) M on). }
    destruct b;cbn [Y Z T vlevel_eval nth] in mark,side;lia.
Qed.

Theorem same b m y z t p : 0<y -> 0<z -> In p (pairs b) ->
  let k:=6+Nat.max (Nat.max m y) (Nat.max z t) in
  val [m;y;z;t] (fst p)=k /\ val [m;y;z;t] (snd p)=k /\ val [m;y;z;t] (base b)=k.
Proof.
  intros py pz mem k. destruct (@constructed b p mem) as [a c].
  pose proof (classify b) as good. apply Forall_forall with (x:=p) in good;[|exact mem].
  destruct good as (w & d & _ & w' & d' & _).
  split;[exact (@value b m y z t _ py pz a w d)|].
  split;[exact (@value b m y z t _ py pz c w' d')|].
  pose proof (classify b) as first.
  apply Forall_forall with (x:=(yes b 0,no b 0)) in first;[|now left].
  destruct first as (_ & _ & _ & wb & db & _).
  exact (@value b m y z t (base b) py pz ltac:(unfold built;repeat eexists) wb db).
Qed.

Theorem flat b m y z t p : 0<y -> 0<z -> In p (pairs b) ->
  SidePack.separates [m;y;z;t] p=false /\
  SideWeight.evicts (base b) [m;y;z;t] p=false.
Proof.
  intros py pz mem. destruct (@same b m y z t p py pz mem) as [a [c d]].
  unfold SidePack.separates,SideWeight.evicts. rewrite a,c,d,!Nat.eqb_refl. auto.
Qed.

Print Assumptions constructed.
Print Assumptions floor.
Print Assumptions end_terms.
Print Assumptions value.
Print Assumptions same.
Print Assumptions flat.
